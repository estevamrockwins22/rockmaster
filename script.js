'use strict';
const $=s=>document.querySelector(s), db=x=>20*Math.log10(x+1e-12), lin=d=>10**(d/20);
let ac, live=null, tracks=[], playing=false, t0=0, pos=0, bypass=false;

/* [chave, rótulo, mín, máx, passo, padrão] */
const CH=[['gain','Ganho dB',-24,24,.5,0],['pan','Pan',-1,1,.05,0],['vol','Volume dB',-60,6,.5,0]];
const FX={'Equalizador':[['hp','Low cut Hz',20,1000,5,20],['lp','High cut Hz',1000,20000,100,20000],['ls','Low shelf dB',-15,15,.5,0],['bf','Bell Hz',80,10000,10,1000],['bg','Bell dB',-15,15,.5,0],['bq','Bell Q',.2,10,.1,1],['hs','High shelf dB',-15,15,.5,0]],
'Compressor':[['thr','Threshold dB',-60,0,1,0],['ratio','Ratio',1,20,.5,1],['att','Attack s',0,.2,.001,.01],['rel','Release s',.02,1,.01,.2],['knee','Knee dB',0,30,1,6],['mk','Makeup dB',0,18,.5,0]],
'Efeitos':[['drive','Saturação',0,10,.1,0],['rev','Reverb',0,1,.01,0],['dly','Delay',0,1,.01,0],['dt','Tempo delay s',.05,1,.01,.3]]};
const MASTER=[['ls','Graves dB',-12,12,.5,0],['bg','Médios dB',-12,12,.5,0],['hs','Agudos dB',-12,12,.5,0],['thr','Comp. threshold dB',-40,0,1,0],['ratio','Comp. ratio',1,8,.1,1],['drive','Saturação',0,4,.1,0],['width','Largura estéreo',0,2,.05,1],['push','Loudness (entrada) dB',-12,18,.1,0],['ceil','Teto dBFS',-6,0,.1,-1]];
const defs=l=>Object.fromEntries(l.map(c=>[c[0],c[5]]));
const chDefs=()=>defs([...CH,...Object.values(FX).flat()]);
let master=defs(MASTER);
const NEUTRAL={...master,ceil:0};

/* EQ e compressor: pontos de partida para rock */
const PRESETS={'Guitarra base':{hp:90,bf:400,bg:-3,hs:2,thr:-18,ratio:3},'Guitarra solo':{hp:120,bf:2500,bg:3,dly:.18,thr:-20,ratio:3},
'Baixo (Rock Bass)':{hp:35,ls:3,bf:800,bg:2,thr:-22,ratio:4,att:.02},'Bateria (Drum Bus)':{ls:2,hs:2,thr:-16,ratio:3,att:.03,rel:.15},
'Caixa':{hp:100,bf:200,bg:3,hs:3,thr:-18,ratio:4,att:.012},'Bumbo':{hp:30,ls:4,bf:350,bg:-5,thr:-18,ratio:4,att:.025},
'Voz masculina':{hp:80,bf:3000,bg:3,hs:2,thr:-22,ratio:4,rev:.12},'Voz feminina':{hp:110,bf:4500,bg:2,hs:3,thr:-22,ratio:3.5,rev:.12}};
/* perfil: [LUFS alvo, graves, médios, agudos, threshold, ratio, saturação, largura] */
const PROFILES={'Classic Rock':[-12,1,0,1,-14,2,.6,1.05],'Alternative Rock':[-11,1,-1,2,-16,2.5,.8,1.15],'Hard Rock':[-10,2,0,1.5,-16,3,1,1.1],'Heavy Metal':[-9,2,-2,2,-18,3.5,1,1.15],'Grunge':[-11,1.5,1,-.5,-15,2.5,1.6,1],'Pop Rock':[-10,.5,0,2,-16,2.5,.4,1.2],'Punk Rock':[-9,0,1.5,1,-18,3.5,1.4,1],'Modern Rock':[-9,1.5,-1,2,-18,3,.8,1.2],'Vintage Analog':[-14,1.5,.5,-1.5,-12,1.8,2,.95],'Radio Ready':[-9,1,0,2,-19,4,.6,1.1]};

const curve=f=>Float32Array.from({length:4097},(_,i)=>f(i/2048-1));
const sat=k=>k>0?curve(x=>Math.tanh(k*x)/k):null;
function impulse(c){const b=c.createBuffer(2,c.sampleRate*1.8,c.sampleRate);for(let n=0;n<2;n++){const d=b.getChannelData(n);let s=1+n;for(let i=0;i<d.length;i++){s=(s*16807)%2147483647;d[i]=(s/1073741823-1)*(1-i/d.length)**3}}return b}
const chain=(...n)=>n.reduce((a,b)=>(a.connect(b),b));
const filt=(c,type,f,q=.707)=>{const n=c.createBiquadFilter();n.type=type;n.frequency.value=f;n.Q.value=q;return n};
const set=(p,v)=>p.value=v;

/* O mesmo grafo serve à reprodução e à exportação */
function buildMaster(c,getP){
  const input=c.createGain(),ls=filt(c,'lowshelf',120),mid=filt(c,'peaking',1500,.7),hs=filt(c,'highshelf',7000),comp=c.createDynamicsCompressor(),sh=c.createWaveShaper(),
  st=c.createGain(),split=c.createChannelSplitter(2),merge=c.createChannelMerger(2),g=[0,1,2,3].map(()=>c.createGain()),push=c.createGain(),lim=c.createDynamicsCompressor(),clip=c.createWaveShaper();
  st.channelCount=2;st.channelCountMode='explicit';sh.oversample='2x';
  chain(input,ls,mid,hs,comp,sh,st,split);
  [[0,0],[1,0],[0,1],[1,1]].forEach(([i,o],k)=>{split.connect(g[k],i);g[k].connect(merge,0,o)});
  chain(merge,push,lim,clip);
  const update=()=>{const p=getP();set(ls.gain,p.ls);set(mid.gain,p.bg);set(hs.gain,p.hs);set(comp.threshold,p.thr);set(comp.ratio,p.ratio);set(comp.attack,.015);set(comp.release,.2);sh.curve=sat(p.drive);
    const a=(1+p.width)/2,b=(1-p.width)/2;[a,b,b,a].forEach((v,k)=>set(g[k].gain,v));set(push.gain,lin(p.push));
    set(lim.threshold,p.ceil<0?p.ceil-1:0);set(lim.ratio,p.ceil<0?20:1);set(lim.knee,0);set(lim.attack,.001);set(lim.release,.1);
    const m=lin(p.ceil);clip.curve=curve(x=>Math.max(-m,Math.min(m,x)))};
  update();return{input,out:clip,update}
}
function buildTrack(c,t,dest,ir){
  const input=c.createGain(),hp=filt(c,'highpass',20),lp=filt(c,'lowpass',20000),ls=filt(c,'lowshelf',150),bell=filt(c,'peaking',1000,1),hs=filt(c,'highshelf',6000),
  comp=c.createDynamicsCompressor(),mk=c.createGain(),sh=c.createWaveShaper(),pan=c.createStereoPanner(),vol=c.createGain(),rv=c.createConvolver(),rg=c.createGain(),d=c.createDelay(1),fb=c.createGain(),dg=c.createGain();
  chain(input,hp,lp,ls,bell,hs,comp,mk,sh,pan,vol,dest);rv.buffer=ir;chain(vol,rv,rg,dest);chain(vol,d,dg,dest);chain(d,fb,d);set(fb.gain,.35);sh.oversample='2x';
  const update=()=>{const p=t.p,solo=tracks.some(x=>x.solo);
    set(input.gain,lin(p.gain)*(t.inv?-1:1));set(hp.frequency,p.hp);set(lp.frequency,Math.min(p.lp,c.sampleRate/2));set(ls.gain,p.ls);set(bell.frequency,p.bf);set(bell.gain,p.bg);set(bell.Q,p.bq);set(hs.gain,p.hs);
    for(const[k,n]of[['threshold','thr'],['ratio','ratio'],['attack','att'],['release','rel'],['knee','knee']])set(comp[k],p[n]);
    set(mk.gain,lin(p.mk));sh.curve=sat(p.drive);set(pan.pan,p.pan);set(vol.gain,t.mute||(solo&&!t.solo)||p.vol<=-60?0:lin(p.vol));set(rg.gain,p.rev*.5);set(dg.gain,p.dly);set(d.delayTime,p.dt)};
  update();return{input,comp,update}
}
function source(c,t,node,from){const s=c.createBufferSource();s.buffer=t.buf;s.connect(node);const late=t.start-from;if(late>=0)s.start(late);else if(-late<t.buf.duration)s.start(0,-late);return s}
const duration=()=>Math.max(0,...tracks.map(t=>t.start+t.buf.duration));
const masterP=()=>bypass?NEUTRAL:master;

function init(){if(ac)return;ac=new AudioContext();const m=buildMaster(ac,masterP),an=ac.createAnalyser(),sp=ac.createChannelSplitter(2),L=ac.createAnalyser(),R=ac.createAnalyser();
  an.fftSize=4096;L.fftSize=R.fftSize=2048;m.out.connect(an);an.connect(ac.destination);m.out.connect(sp);sp.connect(L,0);sp.connect(R,1);live={m,an,L,R,ir:impulse(ac)}}
const refresh=()=>{if(!live)return;tracks.forEach(t=>t.n?.update());live.m.update()};
async function play(){if(!tracks.length)return;init();await ac.resume();halt();if(pos>=duration())pos=0;
  for(const t of tracks){t.n=buildTrack(ac,t,live.m.input,live.ir);t.src=source(ac,t,t.n.input,pos)}t0=ac.currentTime-pos;playing=true;$('#play').textContent='Pausar'}
function halt(){tracks.forEach(t=>{if(t.src){try{t.src.stop()}catch{}t.src.disconnect();t.n.input.disconnect();t.n.comp.disconnect();t.src=t.n=null}});playing=false;$('#play').textContent='Tocar'}
const toggle=()=>{if(playing){pos=ac.currentTime-t0;halt()}else play()};

async function render(rate,p){const len=Math.ceil((duration()+2)*rate),c=new OfflineAudioContext(2,len,rate),m=buildMaster(c,()=>p),ir=impulse(c);
  m.out.connect(c.destination);for(const t of tracks)source(c,t,(()=>{const n=buildTrack(c,t,m.input,ir);return n.input})(),0);return c.startRendering()}

/* LUFS integrado (BS.1770, ponderação K aproximada com biquads), com gating */
async function lufs(buf){const c=new OfflineAudioContext(2,buf.length,buf.sampleRate),s=c.createBufferSource(),sh=filt(c,'highshelf',1682),hp=filt(c,'highpass',38,-6);set(sh.gain,4);s.buffer=buf;chain(s,sh,hp,c.destination);s.start();
  const k=await c.startRendering(),n=Math.round(.4*k.sampleRate),step=Math.round(n/4),d=[0,1].map(i=>k.getChannelData(i)),z=[];
  for(let a=0;a+n<=k.length;a+=step){let e=0;for(const x of d)for(let i=a;i<a+n;i++)e+=x[i]*x[i];z.push(e/n)}
  const L=e=>-.691+10*Math.log10(e+1e-12),avg=a=>a.reduce((x,y)=>x+y,0)/(a.length||1),abs=z.filter(e=>L(e)>-70),gate=L(avg(abs))-10;return L(avg(abs.filter(e=>L(e)>gate)))}
async function analyze(buf){const l=buf.getChannelData(0),r=buf.getChannelData(1),N=l.length,a1=1-Math.exp(-2*Math.PI*250/buf.sampleRate),a2=1-Math.exp(-2*Math.PI*4000/buf.sampleRate);
  let peak=0,tp=0,sq=0,clips=0,mid=0,side=0,x1=0,x2=0,bands=[0,0,0];
  for(let i=0;i<N;i++){for(const d of[l,r]){const v=Math.abs(d[i]);peak=Math.max(peak,v);if(v>=.999)clips++;
      if(v>.5&&i>0&&i<N-2){const h=Math.abs((9*(d[i]+d[i+1])-d[i-1]-d[i+2])/16);tp=Math.max(tp,h)}}
    const m=(l[i]+r[i])/2,s=(l[i]-r[i])/2;sq+=(l[i]**2+r[i]**2)/2;mid+=m*m;side+=s*s;x1+=a1*(m-x1);x2+=a2*(m-x2);bands[0]+=x1*x1;bands[1]+=(x2-x1)**2;bands[2]+=(m-x2)**2}
  const tot=bands.reduce((a,b)=>a+b)||1,rms=Math.sqrt(sq/N);
  return{lufs:await lufs(buf),peak:db(peak),tp:db(Math.max(tp,peak)),rms:db(rms),crest:db(peak)-db(rms),clips,width:Math.sqrt(side/(mid||1)),bands:bands.map(b=>100*b/tot)}}
function show(a,title){const f=x=>x.toFixed(1),[g,m,h]=a.bands,tips=[];
  if(g>60)tips.push('Graves dominantes: reduza graves ou use low cut nas guitarras.');if(h<4)tips.push('Poucos agudos: realce suave em High shelf.');if(a.clips)tips.push('Clipping detectado: reduza o ganho dos canais.');if(a.crest<8)tips.push('Dinâmica baixa: comprima menos.');if(a.width<.1)tips.push('Mix quase mono: abra o pan das guitarras.');
  $('#report').textContent=`${title}\nLUFS integrado: ${f(a.lufs)}\nPeak: ${f(a.peak)} dBFS | True peak (estimado): ${f(a.tp)} dBTP\nRMS: ${f(a.rms)} dBFS | Crest factor (dinâmica): ${f(a.crest)} dB\nAmostras clipadas: ${a.clips}\nLargura (S/M): ${a.width.toFixed(2)}\nEnergia: graves ${f(g)}% | médios ${f(m)}% | agudos ${f(h)}%\n${tips.join('\n')}`}
async function busy(label,fn){if(!tracks.length)return $('#status').value='Importe faixas primeiro';const b=document.querySelectorAll('button');b.forEach(x=>x.disabled=true);$('#status').value=label+'…';
  try{await fn();$('#status').value=label+': concluído'}catch(e){$('#status').value='Erro: '+e.message}finally{b.forEach(x=>x.disabled=false)}}
async function autoMaster(){const name=$('#profile').value,[target,ls,bg,hs,thr,ratio,drive,width]=PROFILES[name];
  const dry=await analyze(await render(48000,NEUTRAL)),[g,,h]=dry.bands;
  if(!isFinite(dry.peak)||dry.lufs<-70)throw Error('mix em silêncio');
  Object.assign(master,{ls:g>60?ls-2:ls,bg,hs:h<4?hs+1.5:hs,thr,ratio,drive,width,ceil:-1,push:0});
  let a;for(let i=0;i<3;i++){a=await analyze(await render(48000,master));master.push=Math.max(-12,Math.min(18,+(master.push+target-a.lufs).toFixed(1)))}
  a=await analyze(await render(48000,master));knobs();refresh();show(a,`Masterização "${name}" (alvo ${target} LUFS)`)}

function wav(buf,bits,norm){const ch=[0,1].map(i=>buf.getChannelData(i));let g=1;if(norm){let p=0;for(const d of ch)for(const v of d)p=Math.max(p,Math.abs(v));if(p)g=lin(-1)/p}
  const by=bits/8,size=buf.length*2*by,v=new DataView(new ArrayBuffer(44+size)),str=(o,s)=>[...s].forEach((c,i)=>v.setUint8(o+i,c.charCodeAt(0)));
  str(0,'RIFF');v.setUint32(4,36+size,true);str(8,'WAVEfmt ');v.setUint32(16,16,true);v.setUint16(20,bits==32?3:1,true);v.setUint16(22,2,true);v.setUint32(24,buf.sampleRate,true);v.setUint32(28,buf.sampleRate*2*by,true);v.setUint16(32,2*by,true);v.setUint16(34,bits,true);str(36,'data');v.setUint32(40,size,true);
  let o=44;for(let i=0;i<buf.length;i++)for(const d of ch){let x=d[i]*g;if(bits==32)v.setFloat32(o,x,true);else{x=Math.max(-1,Math.min(1,x));const n=Math.round(x*(x<0?2**(bits-1):2**(bits-1)-1));for(let b=0;b<by;b++)v.setUint8(o+b,n>>(8*b))}o+=by}
  return new Blob([v],{type:'audio/wav'})}

/* Interface */
const el=(tag,props={},...kids)=>{const e=Object.assign(document.createElement(tag),props);e.append(...kids);return e};
function ctl(obj,[k,label,min,max,step]){const out=el('span',{textContent:obj[k]}),i=el('input',{type:'range',min,max,step});i.value=obj[k];i.oninput=()=>{obj[k]=+i.value;out.textContent=i.value;refresh()};
  return el('label',{className:'ctl'+(k=='vol'?' fader':''),title:label},label,out,i)}
const knobs=()=>$('#master').replaceChildren(...MASTER.map(c=>ctl(master,c)));
function draw(t){const c=t.lane,w=c.width=c.clientWidth||600,h=c.height=56,g=c.getContext('2d'),total=Math.max(duration(),30),d=t.buf.getChannelData(0),x0=t.start/total*w,len=Math.max(1,t.buf.duration/total*w),per=d.length/len;
  g.fillStyle='#f28a2e';for(let x=0;x<len;x++){let m=0;for(let i=x*per|0;i<(x+1)*per&&i<d.length;i++)m=Math.max(m,Math.abs(d[i]));g.fillRect(x0+x,28-m*26,1,m*52+1)}g.fillStyle='#e8e4df';g.fillText(t.name,x0+4,11)}
function ui(){
  $('#timeline').replaceChildren(...tracks.map(t=>{t.lane=el('canvas',{className:'lane'});t.lane.onpointerdown=e=>{const x=e.clientX,s=t.start,total=Math.max(duration(),30),w=t.lane.clientWidth;t.lane.setPointerCapture(e.pointerId);
      t.lane.onpointermove=m=>{t.start=Math.max(0,s+(m.clientX-x)/w*total);draw(t)};t.lane.onpointerup=()=>{t.lane.onpointermove=null;tracks.forEach(draw);if(playing){pos=ac.currentTime-t0;play()}}};return t.lane}));
  tracks.forEach(draw);
  $('#mixer').replaceChildren(...tracks.map(t=>{const flag=(k,label)=>{const b=el('button',{textContent:label,className:t[k]?'on':''});b.onclick=()=>{t[k]=!t[k];b.classList.toggle('on');refresh()};return b};
    const name=el('input',{type:'text',value:t.name,ariaLabel:'Nome do canal'});name.onchange=()=>{t.name=name.value;draw(t)};
    const sel=el('select',{},el('option',{value:'',textContent:'Preset…'}),...Object.keys(PRESETS).map(n=>el('option',{textContent:n})));
    sel.onchange=()=>{if(!sel.value)return;Object.assign(t.p,defs(Object.values(FX).flat()),PRESETS[sel.value]);refresh();ui()};
    const del=el('button',{textContent:'Excluir'});del.onclick=()=>{const was=playing;if(was)pos=ac.currentTime-t0;halt();tracks=tracks.filter(x=>x!==t);ui();if(was)play()};
    t.gr=el('meter',{min:0,max:24,value:0,title:'Redução de ganho'});
    return el('div',{className:'strip'},name,sel,flag('mute','M'),flag('solo','S'),flag('inv','Ø'),del,...CH.map(c=>ctl(t.p,c)),t.gr,...Object.entries(FX).map(([n,l])=>el('details',{},el('summary',{textContent:n}),...l.map(c=>ctl(t.p,c)))))}));
}
$('#file').onchange=async e=>{init();for(const f of e.target.files){$('#status').value='Lendo '+f.name;try{const buf=await ac.decodeAudioData(await f.arrayBuffer());tracks.push({name:f.name.replace(/\.\w+$/,''),buf,start:0,p:chDefs(),mute:false,solo:false,inv:false});$('#status').value=f.name+' importada'}catch{$('#status').value='Formato não suportado: '+f.name}}
  e.target.value='';const was=playing;if(was){pos=ac.currentTime-t0;halt()}ui();if(was)play()};
$('#play').onclick=toggle;$('#stop').onclick=()=>{halt();pos=0};
$('#ab').onclick=()=>{bypass=!bypass;$('#ab').textContent='A/B: '+(bypass?'Sem master':'Processado');refresh()};
$('#profile').append(...Object.keys(PROFILES).map(n=>el('option',{textContent:n})));
$('#analyze').onclick=()=>busy('Analisando',async()=>show(await analyze(await render(48000,master)),'Mix com o master atual'));
$('#auto').onclick=()=>busy('Masterizando',autoMaster);
$('#export').onclick=()=>busy('Exportando',async()=>{const blob=wav(await render(+$('#rate').value,master),+$('#bits').value,$('#norm').checked),url=URL.createObjectURL(blob);el('a',{href:url,download:'rockmaster_master.wav'}).click();setTimeout(()=>URL.revokeObjectURL(url),5000)});
$('#save').onclick=()=>{try{localStorage.setItem('rockmaster',JSON.stringify({master,tracks:tracks.map(t=>t.p)}));$('#status').value='Preset salvo'}catch{$('#status').value='Não foi possível salvar'}};
$('#load').onclick=()=>{try{const s=JSON.parse(localStorage.getItem('rockmaster'));if(!s)throw 0;Object.assign(master,s.master);tracks.forEach((t,i)=>Object.assign(t.p,s.tracks[i]));knobs();ui();refresh();$('#status').value='Preset carregado'}catch{$('#status').value='Nenhum preset válido salvo'}};
$('#reset').onclick=()=>{Object.assign(master,defs(MASTER));tracks.forEach(t=>Object.assign(t.p,chDefs()));knobs();ui();refresh()};
addEventListener('keydown',e=>{if(e.target.matches('input,select,button'))return;if(e.code=='Space'){e.preventDefault();toggle()}if(e.code=='KeyB')$('#ab').click()});

function frame(){requestAnimationFrame(frame);if(!live)return;
  if(playing){pos=ac.currentTime-t0;if(pos>duration()+2){halt();pos=0}}
  $('#time').value=`${pos/60|0}:${(pos%60).toFixed(1).padStart(4,'0')}`;tracks.forEach(t=>{if(t.gr)t.gr.value=-(t.n?.comp.reduction||0)});
  const s=$('#spec').getContext('2d'),f=new Uint8Array(live.an.frequencyBinCount);live.an.getByteFrequencyData(f);s.clearRect(0,0,600,180);s.fillStyle='#f28a2e';
  for(let x=0;x<600;x+=3){const hz=20*1000**(x/600);s.fillRect(x,180,2,-f[Math.min(f.length-1,Math.round(hz*4096/ac.sampleRate))]*.7)}
  const L=new Float32Array(2048),R=L.slice();live.L.getFloatTimeDomainData(L);live.R.getFloatTimeDomainData(R);
  const g=$('#scope').getContext('2d');g.fillStyle='#08080acc';g.fillRect(0,0,180,180);g.fillStyle='#f28a2e';let lr=0,ll=0,rr=0,pk=0;
  for(let i=0;i<2048;i++){const a=L[i],b=R[i];lr+=a*b;ll+=a*a;rr+=b*b;pk=Math.max(pk,Math.abs(a),Math.abs(b));g.fillRect(90+(b-a)*60,90-(a+b)*60,1,1)}
  $('#meters').value=`Peak ${db(pk).toFixed(1)} dBFS | RMS ${db(Math.sqrt((ll+rr)/4096)).toFixed(1)} dBFS | Correlação ${(lr/(Math.sqrt(ll*rr)||1)).toFixed(2)}`}
knobs();frame();
