'use strict';
(() => {
const $ = id => document.getElementById(id);
const all = sel => Array.from(document.querySelectorAll(sel));
const params = new URLSearchParams(location.search);
let zh = (params.get('lang') || navigator.language).toLowerCase().startsWith('zh');
const L = (en,cn) => zh ? cn : en;
const elements = all('[data-zh]').map(el => [el,el.textContent]);
const odd = p => (p[0] & p[1] & p[2] & 1)===1;
const axes = ['x','y','z'], fmt = n => n.toLocaleString('en-US');
const patterns = ['','0123','1234','2345','3456','0246'];
let which=0, set=window.GRID7[0], axis=0, layer=-1, bound=84, form=0;
let marked=new Set(set.map(p=>p.join(',')));
let repoURL='';
if(location.hostname.endsWith('.github.io')){
 const owner=location.hostname.split('.')[0];
 const project=location.pathname.split('/').filter(Boolean)[0];
 if(project && /^[a-z0-9_.-]+$/i.test(project) && project!=='index.html'){
  repoURL='https://github.com/'+owner+'/'+project;
  $('repo').href=repoURL;
  all('.release').forEach(a=>a.href=repoURL+'/releases/download/v1.0.0/'+a.dataset.file);
 }
}
const cube=$('cube'), ctx=cube.getContext('2d'), tip=$('tip');
let yaw=-.618, pitch=.414, w=0, h=0, hits=[], picked=null, drag=null, anim=0, previous=0;
const cells=[];
for(let x=0;x<7;x++)for(let y=0;y<7;y++)for(let z=0;z<7;z++)cells.push([x,y,z]);
function resize(){
 w=cube.clientWidth;h=cube.clientHeight;
 const d=Math.min(devicePixelRatio||1,3);
 cube.width=Math.round(w*d);cube.height=Math.round(h*d);
 ctx.setTransform(d,0,0,d,0,0);draw();
}
function draw(){
 if(w<1||h<1)return;
 hits=[];ctx.clearRect(0,0,w,h);
 const c=Math.cos(yaw),s=Math.sin(yaw), u=Math.cos(pitch),v=Math.sin(pitch);
 const span=(Math.abs(c)+Math.abs(s));
 const scale=Math.min(w/(6*span+1.8),h/(6*(u+span*Math.abs(v))+1.28));
 function pos(p){
  const x=p[0]-3,y=p[1]-3,z=p[2]-3,d=x*s+y*c;
  return [w/2+scale*(x*c-y*s),h/2+scale*(d*v-z*u),d*u+z*v];
 }
 function line(a,b,color,width=1){
  const start=pos(a),end=pos(b);
  ctx.strokeStyle=color;ctx.lineWidth=width;
  ctx.beginPath();ctx.moveTo(start[0],start[1]);ctx.lineTo(end[0],end[1]);ctx.stroke();
 }
 function face(fixed,level,highlight){
  const xy=[0,1,2].filter(i=>i!==fixed);
  const at=(a,b)=>{let p=[0,0,0];p[fixed]=level;p[xy[0]]=a;p[xy[1]]=b;return p;};
  const corners=[[0,0],[6,0],[6,6],[0,6]].map(t=>pos(at(...t)));
  ctx.beginPath();corners.forEach(([x,y])=>ctx.lineTo(x,y));ctx.closePath();
  ctx.fillStyle=highlight?'rgba(255,119,63,.118)':'rgba(204,221,246,.16)';ctx.fill();
  for(let i=0;i<=6;i++){
   const col=highlight?'rgba(197,80,34,.52)':'rgba(66,105,163,.30)';
   line(at(i,0),at(i,6),col,.8);line(at(0,i),at(6,i),col,.8);
  }
 }
 const back=[s<0?6:0,c<0?6:0,v<0?6:0];
 for(let i=0;i<3;i++)face(i,back[i],false);
 if(layer>=0)face(axis,layer,true);
 for(let i=0;i<3;i++)for(let j of [0,6])for(let k of [0,6]){
  const p=[0,0,0];p[(i+1)%3]=j;p[(i+2)%3]=k;
  const q=p.slice();q[i]=6;
  line(p,q,'rgba(31,66,120,.63)',1.2);
 }
 const projected=cells.map(p=>({p,a:pos(p),selected:marked.has(p.join(','))})).sort((a,b)=>a.a[2]-b.a[2]);
 for(const {p,a,selected} of projected){
  const [x,y,d]=a,on=layer<0||p[axis]===layer;
  const r=Math.max(4.25,Math.min(11,scale*.182))*(1+d*.044);
  if(!selected){
   ctx.beginPath();ctx.arc(x,y,on?Math.max(1.25,scale*.037):.95,0,2*Math.PI);
   ctx.fillStyle=on?'rgba(102,125,151,.64)':'rgba(133,148,167,.24)';ctx.fill();continue;
  }
  const hot=odd(p);
  if(!on){
   ctx.beginPath();ctx.arc(x,y,r*.62,0,2*Math.PI);ctx.fillStyle='rgba(68,105,185,.15)';ctx.fill();continue;
  }
  if(picked&&picked.join()==p.join()){
   ctx.beginPath();ctx.arc(x,y,r+4,0,Math.PI*2);ctx.strokeStyle='#142344';ctx.lineWidth=1.45;ctx.stroke();
  }
  ctx.save();ctx.globalAlpha=Math.min(1,.92+d*.028);
  const gradient=ctx.createRadialGradient(x-r*.34,y-r*.44,r*.05,x,y,r*1.05);
  const colors=hot?['#ffd5a3','#ff8752','#ee4c1d','#ad3210']:['#b3d8ff','#548efe','#2055df','#122e97'];
  [0,.27,.65,1].forEach((k,i)=>gradient.addColorStop(k,colors[i]));
  ctx.shadowColor=hot?'#a735153d':'#0f398945';ctx.shadowBlur=r*.44;ctx.shadowOffsetY=r*.32;
  ctx.beginPath();ctx.arc(x,y,r,0,2*Math.PI);ctx.fillStyle=gradient;ctx.fill();
  ctx.restore();hits.push({p,x,y,r});
 }
 ctx.font='italic '+Math.max(15,Math.min(20,scale*.42))+'px Georgia';ctx.textAlign='center';ctx.textBaseline='middle';
 for(let i=0;i<3;i++){
  const t=[0,0,0];t[i]=1;
  const ref=pos([0,0,0]),along=pos(t);
  let nx=along[1]-ref[1],ny=ref[0]-along[0];
  const len=Math.hypot(nx,ny)||1;nx/=len;ny/=len;
  if((i===2&&nx>0)||(i!==2&&ny>0)){nx*=-1;ny*=-1;}
  let a=null,farthest=-Infinity;
  for(const p of [0,6])for(const q of [0,6]){
   const coord=[3,3,3];coord[(i+1)%3]=p;coord[(i+2)%3]=q;
   const b=pos(coord),d=b[0]*nx+b[1]*ny;
   if(d>farthest){farthest=d;a=[b[0]+nx*18,b[1]+ny*18];}
  }
  const tx=Math.max(10,Math.min(w-10,a[0])),ty=Math.max(10,Math.min(h-10,a[1]));
  ctx.strokeStyle='#faf9f5';ctx.lineWidth=4;ctx.strokeText(axes[i],tx,ty);ctx.fillStyle='#1c3d73';ctx.fillText(axes[i],tx,ty);
 }
}
function unpick(){tip.hidden=true;picked=null;}
function pick(e){
 const rect=cube.getBoundingClientRect(),x=e.clientX-rect.left,y=e.clientY-rect.top;
 let found=null,best=Infinity;
 for(let hit of hits){
  const dist=Math.hypot(hit.x-x,hit.y-y);
  if(dist<=hit.r+6&&dist<=best){best=dist;found=hit;}
 }
 if(found){
  picked=found.p;tip.hidden=false;tip.textContent='('+picked.join(', ')+')';
  tip.style.left=Math.max(0,Math.min(w-115,found.x+10))+'px';
  tip.style.top=Math.max(1,found.y-39)+'px';
 }else unpick();
 draw();
}
function spinLabel(){
 const b=$('spin');
 b.setAttribute('aria-pressed',String(!!anim));
 b.title=anim?L('Pause rotation','暂停旋转'):L('Rotate','自动旋转');
 b.setAttribute('aria-label',b.title);
 b.querySelector('use').setAttribute('href',anim?'#pause':'#play');
}
function stop(){cancelAnimationFrame(anim);anim=0;previous=0;spinLabel();}
function step(now){
 if(previous)yaw+=Math.min(60,now-previous)*.00028;
 previous=now;draw();anim=requestAnimationFrame(step);
}
$('spin').onclick=()=>{if(anim){stop();return;}unpick();anim=requestAnimationFrame(step);spinLabel();};
$('reset').onclick=()=>{stop();unpick();yaw=-.618;pitch=.414;layer=-1;slices();draw();};
const clamp=angle=>Math.max(-1.37,Math.min(1.37,angle));
cube.onpointerdown=e=>{
 if(drag)return;
 stop();unpick();cube.setPointerCapture(e.pointerId);
 drag={x:e.clientX,y:e.clientY,yaw,pitch,id:e.pointerId};draw();
};
cube.onpointermove=e=>{
 if(!drag){if(!anim&&e.pointerType==='mouse')pick(e);return;}
 if(drag.id!==e.pointerId)return;
 yaw=drag.yaw-(e.clientX-drag.x)*.009;
 pitch=clamp(drag.pitch+(e.clientY-drag.y)*.008);draw();
};
cube.onpointerup=e=>{
 if(!drag||e.pointerId!==drag.id)return;
 if(Math.hypot(drag.x-e.clientX,drag.y-e.clientY)<5)pick(e);
 drag=null;
};
cube.onpointercancel=()=>{drag=null;};
cube.onpointerleave=()=>{if(!drag){unpick();draw();}};
cube.onkeydown=e=>{
 const dir={ArrowLeft:[.12,0],ArrowRight:[-.12,0],ArrowUp:[0,-.12],ArrowDown:[0,.12]}[e.key];
 if(!dir)return;
 e.preventDefault();stop();unpick();yaw+=dir[0];pitch=clamp(pitch+dir[1]);draw();
};
document.addEventListener('visibilitychange',()=>{if(document.hidden)stop();});
function labels(){
 const n=fmt(set.length*(set.length-1)*(set.length-2)/6);
 $('test').querySelector('span').textContent=L('Check all '+n+' triples','检查全部 '+n+' 个三元组');
 $('leg1').textContent=L('Other points','其余选中点')+' · '+(set.length-set.filter(odd).length);
 $('leg2').textContent=L('All coordinates odd','三坐标均为奇数')+' · '+set.filter(odd).length;
 $('credit').innerHTML=which===0?L('74 points constructed by <a href="https://arxiv.org/abs/2612.00585v1">N. Nishida ↗</a>','74 点构造来自 <a href="https://arxiv.org/abs/2612.00585v1">Nishida ↗</a>'):L('Layers with 13 points: ','含 13 个点的层为 ')+patterns[which].split('').join(', ')+'.';
 $('reset').title=L('Reset view','重置视角');$('reset').setAttribute('aria-label',$('reset').title);spinLabel();
}
function slices(){
 const cross=[0,1,2].filter(x=>x!==axis);
 const board=$('slices');board.replaceChildren();
 const name=axes[axis];
 for(let i=0;i<7;i++){
  const pts=set.filter(p=>p[axis]===i);
  const button=document.createElement('button');
  button.className='slice';button.setAttribute('aria-pressed',String(i===layer));
  button.setAttribute('aria-label',name+' = '+i+', '+pts.length+L(' points',' 个点'));
  let circles='';
  for(let row=0;row<7;row++)for(let col=0;col<7;col++){
   const p=pts.find(q=>q[cross[0]]===row&&q[cross[1]]===col);
   circles+='<circle cx="'+(col*12+7)+'" cy="'+(row*12+7)+'" r="'+(p?3.9:1.45)+'" fill="'+(p?(odd(p)?'#db4a21':'#2157ce'):'#c5cbd3')+'"/>';
  }
  button.innerHTML='<div><span>'+name+'='+i+'</span><b>'+pts.length+'</b></div><svg viewBox="0 0 86 86" aria-hidden="true">'+circles+'</svg>';
  button.onclick=()=>{unpick();layer=layer===i?-1:i;setLayerText();draw();
   if(layer!==-1&&cube.getBoundingClientRect().bottom<window.innerHeight*.21)$('model').scrollIntoView({block:'center'});};
  board.append(button);
 }
 all('#axis button').forEach((b,i)=>{b.setAttribute('aria-pressed',String(axis===i));b.onclick=()=>{axis=i;layer=-1;unpick();slices();draw();};});
 setLayerText();
}
function setLayerText(){
 all('.slice').forEach((b,i)=>b.setAttribute('aria-pressed',String(layer===i)));
 $('clear').disabled=layer<0;
 const n=set.filter(p=>p[axis]===layer).length;
 $('slicenote').textContent=layer<0?L('Select a slice to isolate it in the cube.','点击任一切片，在立方体中单独显示这一层。'):axes[axis]+' = '+layer+'   ·   '+n+L(' of '+set.length+' points',' / '+set.length+' 个点');
}
$('clear').onclick=()=>{layer=-1;unpick();setLayerText();draw();};
$('set').onchange=e=>{which=Number(e.target.value);set=GRID7[which];marked=new Set(set.map(p=>p.join(',')));layer=-1;unpick();labels();slices();projection();draw();};
$('csv').onclick=()=>{
 const blob=new Blob(['x,y,z\n'+set.map(p=>p.join(',')).join('\n')+'\n'],{type:'text/csv'});
 const link=document.createElement('a');link.href=URL.createObjectURL(blob);link.download='grid7-'+set.length+'-'+which+'.csv';link.click();setTimeout(()=>URL.revokeObjectURL(link.href),500);
};
function term(b,c){return 'x + '+(b===1?'':b)+'y + '+(c===1?'':c)+'z  (mod 7)';}
for(let i=0;i<36;i++)$('form').add(new Option(term(1+Math.floor(i/6),1+i%6),i));
$('form').onchange=e=>{form=Number(e.target.value);projection();};
function projection(){
 const bins=Array(7).fill(0),b=1+Math.floor(form/6),c=1+form%6;
 for(const [x,y,z] of set)bins[(x+b*y+c*z)%7]++;
 const top=Math.max(...bins),span=top-Math.min(...bins),pairs=bins.reduce((a,v)=>a+v*(v-1)/2,0);
 $('bars').innerHTML=bins.map((n,i)=>'<div class="bar '+(n===top?'hot':'')+'"><span>'+n+'</span><i style="height:'+n/top*67+'%"></i><b>'+i+'</b></div>').join('');
 $('projintro').textContent=L('Choose a linear form to group the current '+set.length+' points by remainder. Paper 03 concerns hypothetical 75-point sets.','任选一个线性形式，按余数对当前的 '+set.length+' 个点分组。第三篇论文讨论的是假设存在的 75 点集。');
 $('energy').textContent=L('Pairs in the same class: '+pairs+'   ·   Range: '+span,'同类点对 '+pairs+'   ·   类大小极差 '+span);
}
$('test').onclick=()=>{
 let triples=0,bad=0;
 for(let i=0;i<set.length;i++)for(let j=i+1;j<set.length;j++){
  const u=set[j].map((x,k)=>x-set[i][k]);
  for(let l=j+1;l<set.length;l++){
   triples++;const v=set[l].map((x,k)=>x-set[i][k]);
   if(u[0]*v[1]===u[1]*v[0]&&u[0]*v[2]===u[2]*v[0]&&u[1]*v[2]===u[2]*v[1])bad++;
  }
 }
 const ok=!bad&&marked.size===set.length;
 $('proofhead').textContent=ok?L('No collinear triples','没有共线三元组'):L('Invalid configuration','构型检查失败');
 $('prooftext').textContent=L('Checked all '+fmt(triples)+' triples in this '+set.length+'-point example, including unequal spacings.','已检查当前 '+set.length+' 点构型中全部 '+fmt(triples)+' 个三元组，包含间距不相等的情形。');
 $('stats').innerHTML='<div><strong>'+marked.size+'</strong><span>'+L('Distinct sites','不同格点')+'</span></div><div><strong>'+fmt(triples)+'</strong><span>'+L('Triples','三元组')+'</span></div><div><strong>'+bad+'</strong><span>'+L('Collinear','共线')+'</span></div>';
 $('method').textContent=L('For each triple the browser checks whether all three components of the cross product vanish. This verifies the selected example only.','浏览器使用整数运算，检查两条差向量的叉积是否为零。这个检查只验证当前构型。');
 $('proof').showModal();
};
$('close').onclick=$('done').onclick=()=>$('proof').close();
const results=[
 [98,0,'Parallel lines','平行直线计数','Each of the 49 parallel rows contains at most two points. Counting them gives the first upper bound.','49 条平行格线中每条至多容纳两个点，相加得到最初的上界。','upper98','early/AuditBounds'],
 [91,0,'Three perpendicular full layers','三个互相垂直的满层','A legal set of at least 84 points has a direction with no 14-point layer. Each of its seven layers has at most 13 points.','任何至少有 84 点的合法点集，都有一个方向不存在 14 点满层。这个方向的七层各至多有 13 点。','Ortho.upper91','early/Perpendicular'],
 [89,1,'Four dense layers','四个稠密层','At 90 points the seven layers have a total deficit of one from the cap of 13. Four equally spaced 13-point layers would be unavoidable.','90 点时，七层相对每层 13 点的总亏损只有 1。必然出现四个等间距的 13 点层，与扩张上限矛盾。','Thirteen.Compiled.upper89','early/Win89'],
 [88,1,'The last nine profiles','剩余九种高度分布','Of the 28 ordered profiles at size 89, the four-layer test handles 19. Two five-layer tests exclude the remaining nine.','89 点时共有 28 种有序高度分布。四层判据排除 19 种，两个五层判据处理其余 9 种。','Local.range_74_88','early/Local88'],
 [87,1,'Uneven deficits','不均匀的层亏损','At size 88 a progression of four layers must meet thresholds 13, 13, 12, 12 in one orientation. Projection constraints limit its extensions.','88 点时必然存在四个等间距的层，沿某个方向依次至少有 13、13、12、12 个点。投影约束限制其扩张。','Local.upper87','early/Local87'],
 [86,1,'Additional five-layer tests','增加五层判据','Three four-layer tests leave six of the 210 ordered profiles at size 87. Two more tests close the remaining cases.','87 点的 210 种有序高度分布经三个四层判据筛选后还剩 6 种，再用两个五层判据排除。','Local.upper86','early/Local86'],
 [85,1,'Forcing equality','利用取等条件','At 86 points equality in a capacity estimate forces four layers to have size 13. Two further tests handle the other 76 profiles.','86 点时，容量估计取等会迫使四层均有 13 点。其余 76 种高度分布由另两个判据排除。','Local.upper85','early/Local85'],
 [84,1,'One unit of slack','只剩一个单位的余量','The 924 height profiles at size 85 are covered by finite layer tests. Lean checks both coverage and extensions, with no external search premise.','在 85 点情形，有限个分层判据覆盖了 924 种高度分布。Lean 验证了覆盖和扩张限制，定理不再需要外部搜索假设。','Local.upper84','early/Local84'],
 [83,2,'Covering five-layer cores','覆盖五层核心','One route uses 28 jobs and 1,332 stored cores. Lean checks the reduction. The claim that every required prefix was found depends on external searches.','一条路线使用 28 项任务和 1,332 个核心。Lean 证明归约，所需前缀是否全部找到仍依赖外部搜索。','Joint.one_run_suffices','middle/BothRuns'],
 [82,2,'Deleting a point','删除一个点','Deleting one point maps 1,519 profiles for 83 points to 517 distinct exclusion tasks. A second proof uses a cover of 58 jobs.','删去一个点，把 83 点的 1,519 种代表分布归约到 517 项排除任务。另一条路线使用 58 项覆盖任务。','Trim.upper82','trim/TrimVerified'],
 [81,2,'Excluding 2,520 profiles','排除 2,520 种分布','The final theorem assumes Checked. The external solver covers 2,520 profiles in 287 groups and 20 batches. The repeat run matched the group counters.','最终定理仍以 Checked 为前提。外部程序分 20 批、287 组处理了 2,520 种高度分布，复跑后各组几何计数一致。','Blanket.bound','final/Routes82']
];
const colors=['#163359','#2153c3','#b13d19'];
function explain(){
 const row=results.find(x=>x[0]===bound);
 all('#pathway button').forEach(b=>b.setAttribute('aria-pressed',String(+b.textContent===bound)));
 $('trust').style.setProperty('--color',colors[row[1]]);
 $('trust').textContent=L(['Lean kernel','Lean + native evaluation','Lean + external search'][row[1]],['Lean 内核','Lean 与原生计算','Lean 与外部搜索'][row[1]]);
 $('btitle').textContent=L(row[2],row[3]);$('exp').textContent=L(row[4],row[5]);
 $('theorem').href=(repoURL?repoURL+'/blob/v1.0.0/':'')+'lean/Upper81/'+row[7]+'.lean';
 $('theorem').querySelector('code').textContent='Grid7.'+row[6];
}
results.forEach(([n,level])=>{
 const b=document.createElement('button');b.textContent=n;
 b.style.setProperty('--color',colors[level]);b.onclick=()=>{bound=n;explain();};
 $('pathway').append(b);
});
function language(){
 document.documentElement.lang=zh?'zh-CN':'en';
 document.title=L('Grid7 · No three in line','Grid7 · 格点上的三点不共线');
 for(const [node,en] of elements)node.textContent=L(en,node.dataset.zh);
 $('language').textContent=L('中文','EN');
 $('language').lang=L('zh','en');
 if(repoURL)$('repo').querySelector('b').textContent='GitHub';
 $('set').replaceChildren();
 GRID7.forEach((pts,i)=>{
  const label=pts.length+L(' points · ',' 点 · ')+(i===0?L('Nishida','Nishida 构造'):'x = '+patterns[i].split('').join(', '));
  $('set').add(new Option(label,i));
 });
 $('set').value=which;labels();slices();projection();explain();
}
$('language').onclick=()=>{zh=!zh;language();};
all('.cmd button').forEach(b=>b.onclick=async()=>{
 const code=b.previousElementSibling;
 try{
  await navigator.clipboard.writeText(code.textContent);
  b.textContent=L('Copied','已复制');
 }catch{
  const r=document.createRange();r.selectNodeContents(code);
  const s=getSelection();s.removeAllRanges();s.addRange(r);
  b.textContent=L('Ctrl+C','请复制');
 }
 setTimeout(()=>b.textContent=L('Copy','复制'),1700);
});
language();
new ResizeObserver(resize).observe(cube);resize();
})();
