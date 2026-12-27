// Independent re-implementation: minimise max(TB,B) over type down-sets.
// mode 0: full enumeration (no pruning), mode 1: branch and bound with prune at target.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned long long u64;
int n, mode; u64 target; u64 Cb[64][64];
int H[64], p[64]; u64 nodes=0, nbad=0, nleaves=0; u64 minval;
int bestH[64];
u64 C(int a,int b){ if(b<0||a<0||b>a) return 0; return Cb[a][b]; }
// compute full bound from scratch from heights (independent of incremental code)
u64 full(void){
  int q[64]; memset(q,0,sizeof q);
  for(int b=0;b<n;b++){ if(H[b]<0) continue; int lo=(b==0)?1:0; for(int a=lo;a<=H[b];a++) q[b+a]++; }
  u64 TB=0,B=0;
  for(int k=1;k<=n;k++){ int g=(k<n)?q[k]:0; u64 w=1; if(k>=2 && q[k-1]>1) w=q[k-1]; TB+=w*C(n-g,k-g);} 
  for(int k=2;k<=n;k++){ u64 v=(u64)q[k-1]*C(n,k); if(v>B)B=v; }
  return TB>B?TB:B;
}
void rec(int b){
  nodes++;
  // p[k] final for k<=b-1 (columns 0..b-1 fixed). compute partial bounds from scratch-ish
  if(mode==1 && b>=1){
    u64 TB=0,B=0;
    for(int k=1;k<=b-1 && k<=n-1;k++){ u64 w=1; if(k>=2&&p[k-1]>1) w=p[k-1]; TB+=w*C(n-p[k],k-p[k]); }
    for(int k=2;k-1<=b-1 && k<=n;k++){ u64 v=(u64)p[k-1]*C(n,k); if(v>B)B=v; }
    if(TB>=target||B>=target) return;
  }
  int maxh;
  if(b==n){ goto leaf; }
  if(b==0) maxh=n-1; else if(b==1) maxh=(H[0]>0?H[0]:0); else maxh=H[b-1];
  if(b>=1 && H[b-1]<0 && b>=2) { // all later empty
    for(int c=b;c<n;c++) H[c]=-1; goto leaf; }
  if(maxh>n-1-b) maxh=n-1-b;
  {
  int lo=(b==0)?0:-1;
  for(int h=lo;h<=maxh;h++){
    H[b]=h; int alo=(b==0)?1:0;
    for(int a=alo;a<=h;a++) p[b+a]++;
    rec(b+1);
    for(int a=alo;a<=h;a++) p[b+a]--;
  }
  H[b]=-1; return;
  }
leaf:
  nleaves++;
  { u64 v=full(); if(v<minval){minval=v; memcpy(bestH,H,sizeof H);} if(v<target){ nbad++; if(nbad<=3){ printf("  bad: val=%llu H=",v); for(int c=0;c<n;c++)printf("%d,",H[c]); printf("\n");} } }
  // restore H beyond b not needed
}
int main(int argc,char**argv){
  for(int i=0;i<64;i++){Cb[i][0]=1; for(int j=1;j<=i;j++) Cb[i][j]=Cb[i-1][j-1]+(j<=i-1?Cb[i-1][j]:0);} 
  int n0=atoi(argv[1]), n1=atoi(argv[2]); mode=atoi(argv[3]);
  for(n=n0;n<=n1;n++){
    target=1ULL<<(n-1); nodes=nbad=nleaves=0; minval=~0ULL; memset(p,0,sizeof p); for(int i=0;i<64;i++)H[i]=-1;
    rec(0);
    printf("n=%d mode=%d nodes=%llu leaves=%llu bad=%llu min_over_leaves=%llu target=%llu\n",n,mode,nodes,nleaves,nbad,minval,target);
    fflush(stdout);
  }
}
