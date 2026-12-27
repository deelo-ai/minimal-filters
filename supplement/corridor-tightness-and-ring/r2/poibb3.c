/* C port of poibb3.py. usage: ./poibb3 n0 n1 hyb(0/1)  */
#include <stdio.h>
#include <stdlib.h>
typedef unsigned long long u64;
static int n, hyb; static u64 target, Cb[64][64];
static int p[64], H[64];
static u64 nodes, bad, mn; static int exH[64];
static u64 C(int a,int b){ return (b<0||b>a||a<0)?0:Cb[a][b]; }
static void addcol(int b,int h,int s){ for(int a=(b==0?1:0);a<=h;a++) p[b+a]+=s; }
static u64 term(int k){ int pk=(k<n)?p[k]:0; u64 w=(k==1)?1:(p[k-1]>1?p[k-1]:1); return w*C(n-pk,k-pk); }
static void rec(int b,u64 tb,u64 bb){
  nodes++;
  if(tb>=target||bb>=target) return;
  if(b==n){ u64 v=tb+term(n); if(bb>v)v=bb; if((u64)p[n-1]>v)v=p[n-1];
    if(v<target){ bad++; if(v<mn){mn=v; for(int i=0;i<n;i++)exH[i]=H[i];} } return; }
  int lo,hi;
  if(b==0){lo=0;hi=n-1;}
  else if(b==1){lo=-1;hi=n-2; int m=H[0]>0?H[0]:0; if(m<hi)hi=m;}
  else { if(H[b-1]<0){lo=hi=-1;} else {lo=-1;hi=n-1-b; if(H[b-1]<hi)hi=H[b-1];} }
  for(int h=lo;h<=hi;h++){
    H[b]=h; if(h>=0) addcol(b,h,1);
    u64 tb2=tb,bb2=bb;
    if(b>=1){ tb2=tb+term(b); u64 x=(u64)p[b]*C(n,b+1); if(x>bb2)bb2=x;
      if(hyb){ u64 y=tb2+(u64)(p[b]>1?p[b]:1)*C(n,b+1); if(y>bb2)bb2=y; } }
    rec(b+1,tb2,bb2);
    if(h>=0) addcol(b,h,-1);
  }
  H[b]=-1;
}
int main(int argc,char**argv){
  for(int a=0;a<64;a++){Cb[a][0]=1;for(int b=1;b<=a;b++)Cb[a][b]=Cb[a-1][b-1]+(b<=a-1?Cb[a-1][b]:0);}
  int n0=atoi(argv[1]),n1=atoi(argv[2]); hyb=atoi(argv[3]);
  for(n=n0;n<=n1;n++){
    target=1ULL<<(n-1); nodes=bad=0; mn=~0ULL;
    for(int i=0;i<64;i++){p[i]=0;H[i]=-1;}
    rec(0,0,0);
    printf("n=%d mode=%s nodes=%llu bad=%llu min=",n,hyb?"TB,B,HB":"TB,B",nodes,bad);
    if(bad){printf("%llu ex_heights=",mn); for(int i=0;i<n;i++)printf("%d ",exH[i]);} else printf(">=target");
    printf(" target=%llu\n",target); fflush(stdout);
  }
}
