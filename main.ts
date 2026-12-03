// Nonogram solver: exact line solving, CDCL with lazily explained line propagation, decisions ranked by loopy belief
// propagation, and a portfolio of runs bounded by counted work, never the clock. README.md describes it.
import{mkdirSync,readdirSync,readFileSync,writeFileSync}from'node:fs';
const E=process.env,I=E.MAKEFUN_INPUT_DIR??'/input',O=E.MAKEFUN_OUTPUT_DIR??'/output',Z=1<<20,cK=new Int32Array(Z*6),cO=new Int32Array(Z*5),cS=new Uint8Array(Z),kw=new Int32Array(5),ow=new Int32Array(5),I32=n=>new Int32Array(n),U8=n=>new Uint8Array(n),F64=n=>new Float64Array(n);
function solve(W,H,rows,cols,B,{g=0,sd=0,ni=0,rb=20,dm=.3}={}){
cS.fill(0);let rs=Math.imul(sd+1,0x9e3779b1)|1;const rnd=()=>(rs^=rs<<13,rs^=rs>>>17,rs^=rs<<5,(rs>>>0)/4294967296);
const N=H+W,S=W*H,C=U8(S).fill(3),len=I32(N),fst=I32(N),stp=I32(N),cl=rows.concat(cols),ML=Math.max(W,H),L1=ML+1;
for(let y=0;y<H;y++)len[y]=W,fst[y]=y*W,stp[y]=1;
for(let x=0;x<W;x++)len[H+x]=H,fst[H+x]=x,stp[H+x]=W;
let MK=0;for(const c of cl)MK=Math.max(MK,c.length);
const m=U8(ML),cov=I32(L1),los=cl.map(c=>{const lo=I32(c.length+1);for(let j=1;j<=c.length;j++)lo[j]=lo[j-1]+c[j-1]+1;return lo}),tr=I32(S),qu=I32(N),inQ=U8(N),bpd=U8(N).fill(1),lvl=I32(S),rsn=I32(S),bnd=I32(S),tp=I32(S);
let tl=0,qh=0,qn=0,K=0,V=0;
const push=l=>{if(!inQ[l])inQ[l]=1,qu[(qh+qn++)%N]=l},
asg=(i,v,r,b,sk)=>{C[i]=v;lvl[i]=V;rsn[i]=r;bnd[i]=b;tp[i]=tl;tr[tl++]=i;const y=i/W|0,x=H+i%W;bpd[y]=bpd[x]=1;if(y!==sk)push(y);if(x!==sk)push(x)},
flush=()=>{for(;qn>0;qn--,qh=(qh+1)%N)inQ[qu[qh]]=0};
function ls(l){const L=len[l],s0=fst[l],st=stp[l];let h=Math.imul(l+1,0x9e3779b1);kw.fill(0);
for(let t=0,p=s0;t<L;t++,p+=st)m[t]=C[p],kw[t>>4]|=C[p]<<((t&15)<<1);
for(let q=0;q<5;q++)h=Math.imul(h^kw[q],0x85ebca6b),h^=h>>>13;
const sl=(h^h>>>16)&Z-1,kb=sl*6,ob=sl*5;let hit=cS[sl]!==0&&cK[kb]===l;
for(let q=0;hit&&q<5;q++)if(cK[kb+1+q]!==kw[q])hit=!1;
if(hit){if(cS[sl]===2)return!1;for(let q=0;q<5;q++)ow[q]=cO[ob+q]}
else{cK[kb]=l;for(let q=0;q<5;q++)cK[kb+1+q]=kw[q];const ok=dp(l);cS[sl]=ok?1:2;if(!ok)return!1;for(let q=0;q<5;q++)cO[ob+q]=ow[q]}
for(let t=0,p=s0,b0=tl;t<L;t++,p+=st){const v=ow[t>>4]>>>((t&15)<<1)&3;if(v!==m[t])asg(p,v,-2-l,b0,l)}return!0}
const nf=I32(L1),ne=I32(L1),Le=I32(ML),Re=I32(ML),Fv=U8(MK*L1),Uv=U8(MK*L1),pF=I32(MK*(L1+1)),pR=I32(MK*(L1+1));
function fwd(l,mm){const L=len[l],c=cl[l],k=c.length,lo=los[l];
for(let t=0;t<L;t++)nf[t+1]=nf[t]+(mm[t]&1?0:1),ne[t+1]=ne[t]+(mm[t]>>1?0:1);
if(!k)return ne[L]===0;const D=L-lo[k]+2;
for(let d=0;d<D;d++)Fv[d]=ne[d]===0&&nf[d+c[0]]===nf[d]?1:0;
for(let j=1;j<k;j++){const b=c[j],s0=lo[j];for(let d=0,o=j*D,T=0;d<D;d++,o++)T=(T|Fv[o-D])&mm[s0-1+d]>>1,Fv[o]=T&(nf[s0+d+b]===nf[s0+d]?1:0)}
for(let d=0,o=(k-1)*D,e=lo[k]-1;d<D;d++)if(Fv[o+d]&&ne[L]===ne[e+d])return!0;return!1}
function dp(l){K+=2;if(!fwd(l,m))return!1;const L=len[l],c=cl[l],k=c.length,lo=los[l];ow.fill(0);
if(!k){for(let t=0;t<L;t++)ow[t>>4]|=2<<((t&15)<<1);return!0}
const D=L-lo[k]+2,D1=D+1;
for(let d=0,o=(k-1)*D,e=lo[k]-1;d<D;d++)Uv[o+d]=ne[L]===ne[e+d]?1:0;
for(let j=k-2;j>=0;j--){const b=c[j+1],s1=lo[j+1];for(let d=D-1,o=j*D+d,U=0;d>=0;d--,o--)U=(U|Uv[o+D]&(nf[s1+d+b]===nf[s1+d]?1:0))&m[s1-1+d]>>1,Uv[o]=U}
cov.fill(0,0,L+1);
for(let j=0;j<k;j++){const b=c[j],s0=lo[j];for(let d=0,o=j*D,q=j*D1;d<D;d++,o++,q++){const r=Uv[o]&&nf[s0+d+b]===nf[s0+d]?1:0;pF[q+1]=pF[q]+Fv[o];pR[q+1]=pR[q]+r;if(r&&Fv[o])cov[s0+d]++,cov[s0+d+b]--}}
for(let t=0;t<L;t++)Le[t]=m[t]>>1?t>0&&m[t-1]>>1?Le[t-1]:t:-1;
for(let t=L-1;t>=0;t--)Re[t]=m[t]>>1?t<L-1&&m[t+1]>>1?Re[t+1]:t:-1;
const any=(q,j,a,z)=>(a<0&&(a=0),z>D-1&&(z=D-1),a<=z&&q[j*D1+z+1]>q[j*D1+a]);
for(let t=0,run=0,jA=0;t<L;t++){run+=cov[t];let v=run>0?1:0;
if(m[t]>>1){const a=Le[t],z=Re[t];while(lo[jA]<t+2-D)jA++;
for(let j=jA;j<=k&&lo[j]<=t+1;j++){if(j?!any(pF,j-1,a-lo[j]+1,t-lo[j]+1):a)continue;if(j===k?z!==L-1:!any(pR,j,t+1-lo[j],z+1-lo[j]))continue;v|=2;break}}
if(!v)return!1;ow[t>>4]|=v<<((t&15)<<1)}return!0}
const cls=[],wl=[];for(let q=0;q<2*S;q++)wl.push([]);let qhd=0,cC=-1,cL=-1;
function prop(){for(;;){while(qhd<tl){const p=tr[qhd++],fl=2*p+2-C[p],ws=wl[fl],n=ws.length;let i=0,j=0;
while(i<n){const cr=ws[i++],c=cls[cr];if(c===null)continue;if(c[0]===fl)c[0]=c[1],c[1]=fl;const w0=c[0];
if(C[w0>>1]===(w0&1)+1){ws[j++]=cr;continue}let k=2;while(k<c.length&&C[c[k]>>1]===2-(c[k]&1))k++;
if(k<c.length){c[1]=c[k];c[k]=fl;wl[c[1]].push(cr);continue}ws[j++]=cr;
if(C[w0>>1]!==3){while(i<n)ws[j++]=ws[i++];ws.length=j;cC=cr;cL=-1;flush();return!1}asg(w0>>1,(w0&1)+1,cr,0,-1)}ws.length=j}
if(!qn)return!0;const l=qu[qh];qh=(qh+1)%N;qn--;inQ[l]=0;if(!ls(l)){cL=l;cC=-1;flush();return!1}}}
const rm=F64(S).fill(.5),cm=F64(S).fill(.5);if(ni)for(let i=0;i<S;i++)rm[i]+=(rnd()-.5)*ni,cm[i]+=(rnd()-.5)*ni;
const Fs=F64((MK+1)*L1),Bs=F64((MK+1)*L1),Ws=F64((MK+1)*L1),qf=F64(ML),qe=F64(ML),dd=F64(L1);
function bpl(l){const L=len[l],s0=fst[l],st=stp[l],c=cl[l],k=c.length,inc=l<H?cm:rm,out=l<H?rm:cm;let unk=0;
for(let t=0,p=s0;t<L;t++,p+=st){const v=C[p];if(v===3)unk++,qf[t]=inc[p],qe[t]=1-inc[p];else qf[t]=v===1?1:0,qe[t]=v===1?0:1}
if(!unk)return;K++;const lo=los[l],D=L-lo[k-1]-c[k-1]+1;
for(let j=0;j<k;j++)for(let d=0,o=j*D;d<D;d++,o++){let w=1;for(let t=lo[j]+d,e=t+c[j];t<e;t++)w*=qf[t];Ws[o]=w}
for(let d=0,pre=1;d<D;d++)Fs[d]=pre*Ws[d],pre*=qe[d];
for(let j=1;j<k;j++)for(let d=0,o=j*D,T=0;d<D;d++,o++)T=(T+Fs[o-D])*qe[lo[j]-1+d],Fs[o]=T*Ws[o];
for(let d=D-1,o=(k-1)*D+d,suf=1,t=L-1;d>=0;d--,o--){for(;t>=lo[k-1]+d+c[k-1];t--)suf*=qe[t];Bs[o]=suf}
for(let j=k-2;j>=0;j--)for(let d=D-1,o=j*D+d,U=0;d>=0;d--,o--)U=(U+Ws[o+D]*Bs[o+D])*qe[lo[j+1]-1+d],Bs[o]=U;
let Zs=0;dd.fill(0,0,L+1);
for(let j=0;j<k;j++)for(let d=0,o=j*D;d<D;d++,o++){const w=Fs[o]*Bs[o];if(!j)Zs+=w;dd[lo[j]+d]+=w;dd[lo[j]+d+c[j]]-=w}
if(!(Zs>1e-250))return;
for(let t=0,p=s0,run=0;t<L;t++,p+=st){run+=dd[t];if(C[p]!==3)continue;const pf=run>0?run/qf[t]:0,pe=Zs-run>0?(Zs-run)/qe[t]:0;if(!(pf+pe>0))continue;
let x=(1-dm)*(pf/(pf+pe))+dm*out[p];x=x<1e-9?1e-9:x>1-1e-9?1-1e-9:x;if(x>out[p]+1e-3||x<out[p]-1e-3)bpd[l<H?H+t:t]=1;out[p]=x}}
const bp=cap=>{for(let it=0,a=1;it<cap&&a;it++){a=0;for(let l=0;l<N;l++)if(bpd[l])bpd[l]=0,a=1,bpl(l)}};
const seen=U8(S),ph=U8(S),lim=I32(S+2),xm=U8(ML),ym=U8(ML),lr=[];let pc=0;
const add=x=>{const v=x>>1;if(seen[v]||!lvl[v])return;seen[v]=1;lvl[v]>=V?pc++:lr.push(x)},
why=(l,b,ex)=>{const L=len[l],s0=fst[l],st=stp[l];let pt=-1;
for(let t=0,p=s0;t<L;t++,p+=st)if(p===ex)pt=t,xm[t]=3-C[p];else xm[t]=C[p]!==3&&tp[p]<b?C[p]:3;
const dead=(a,z)=>{K+=.25;for(let t=0;t<L;t++)ym[t]=t===pt||t>=a&&t<=z?xm[t]:3;return!fwd(l,ym)};
let lo=0,hi=(pt<0?L-1:pt)+1;while(hi-lo>1){const md=lo+hi>>1;dead(md,L-1)?lo=md:hi=md}
const a=lo;lo=(pt<0?a:pt)-1;hi=L-1;while(hi-lo>1){const md=lo+hi>>1;dead(a,md)?hi=md:lo=md}
for(let t=0;t<L;t++)if(t<a||t>hi)xm[t]=3;
if(g){const c0=pt<0?a+hi>>1:pt;for(let d=Math.max(c0-a,hi-c0);d>0;d--)for(const t of[c0-d,c0+d]){if(t<a||t>hi||t===pt||xm[t]===3)continue;const kp=xm[t];xm[t]=3;K+=.25;if(fwd(l,xm))xm[t]=kp}}
for(let t=a,p=s0+a*st;t<=hi;t++,p+=st)if(t!==pt&&xm[t]!==3)add(2*p+2-C[p])};
function an(){lr.length=1;pc=0;if(cC>=0)for(const x of cls[cC])add(x);else why(cL,tl,-1);let ix=tl-1,p;
for(;;){while(!seen[tr[ix]])ix--;p=tr[ix--];seen[p]=0;if(!--pc)break;const r=rsn[p];if(r>=0){const c=cls[r];for(let k=1;k<c.length;k++)add(c[k])}else why(-2-r,bnd[p],p)}
lr[0]=2*p+2-C[p];let bl=0,bi=1;for(let k=1;k<lr.length;k++){const v=lr[k]>>1;seen[v]=0;if(lvl[v]>bl)bl=lvl[v],bi=k}
if(lr.length>1)[lr[1],lr[bi]]=[lr[bi],lr[1]];return bl}
const bt=lv=>{if(V<=lv)return;while(tl>lim[lv+1]){const i=tr[--tl];ph[i]=C[i];bpd[i/W|0]=bpd[H+i%W]=1;C[i]=3}qhd=tl;V=lv},
luby=x=>{let sz=1,sq=0;while(sz<x+1)sq++,sz=2*sz+1;while(sz-1!==x)sz=sz-1>>1,sq--,x%=sz;return 2**sq};
const bat=I32(S),cf=F64(S);let bl=0,bq=0,stale=1,rf=0;
const refresh=()=>{bp(rf++?10:30);bl=0;for(let i=0;i<S;i++)if(C[i]===3){const a=rm[i]*cm[i],b=a/(a+(1-rm[i])*(1-cm[i]));ph[i]=b>=.5?1:2;cf[i]=Math.abs(b-.5);bat[bl++]=i}
bat.subarray(0,bl).sort((a,b)=>cf[b]-cf[a]||a-b);bq=0;stale=0};
for(let l=0;l<N;l++)push(l);
let ok=prop(),nc=0,nr=0,nx=rb,mx=2000,nl=0;
while(ok){if(!prop()){if(!V){ok=!1;break}nc++;K+=50;bt(an());
if(lr.length===1)asg(lr[0]>>1,(lr[0]&1)+1,-1,0,-1);else{const c=Int32Array.from(lr),cr=cls.length;cls.push(c);wl[c[0]].push(cr);wl[c[1]].push(cr);nl++;asg(c[0]>>1,(c[0]&1)+1,cr,0,-1)}
if(nc%16===0)stale=1;if(K>B)ok=!1;continue}
if(tl===S)break;if(K>B){ok=!1;break}
if(nc>=nx)nx=nc+luby(++nr)*rb,bt(0),stale=1;
if(nl>mx){const cd=[];for(let cr=0;cr<cls.length;cr++){const c=cls[cr];if(c===null||c.length<=2)continue;const v=c[0]>>1;if(C[v]!==3&&rsn[v]===cr)continue;cd.push(cr)}
cd.sort((a,b)=>cls[b].length-cls[a].length||a-b);for(let q=0;q<cd.length>>1;q++)cls[cd[q]]=null;nl-=cd.length>>1;mx=Math.floor(mx*1.1)}
let i=-1;while(i<0){if(stale||bq>=bl)refresh();while(bq<bl&&i<0)if(C[bat[bq++]]===3)i=bat[bq-1]}
lim[++V]=tl;asg(i,ph[i],-1,0,-1)}
return{cell:C,ok,work:K,nodes:nc}}
const cue=s=>(s=s.trim())&&s!=='0'?s.split(/\s+/).map(Number):[];
const P=readdirSync(I).sort().map(id=>{const ln=readFileSync(`${I}/${id}/puzzle.txt`,'utf8').trim().split('\n'),[W,H]=ln[0].trim().split(/\s+/).map(Number);return{id,W,H,r:ln.slice(1,1+H).map(cue),c:ln.slice(1+H,1+H+W).map(cue)}}),
put=(p,c)=>{let t='';for(let y=0;y<p.H;y++){for(let x=0;x<p.W;x++)t+=c[y*p.W+x]===1?'#':'.';t+='\n'}mkdirSync(`${O}/${p.id}`,{recursive:!0});writeFileSync(`${O}/${p.id}/solution.txt`,t)};
for(const p of P)put(p,[]);let left=3.5e6;
for(const o of[{},{g:1},{sd:3,ni:.2},{rb:10},{g:1,sd:1,ni:.2},{dm:.5},{g:1,dm:.5}])for(const p of P)if(!p.ok&&left>0){const r=solve(p.W,p.H,p.r,p.c,Math.min(1e6,left),o);left-=r.work;p.ok=r.ok;put(p,r.cell)}
