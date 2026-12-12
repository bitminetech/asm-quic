typedef unsigned long long word;
typedef unsigned __int128 wide;
extern word quic_idle_reset(word *, const word *, const word *);
#define NONE (~0ULL)
#define LAST (NONE-1)
#define MS (NONE/1000)
static const word cases[][10]={
 {0,0,100,0,0,0,0,64,NONE,NONE},
 {0,20,100,1,0,0,0,0,20100,1100},
 {10000,1,50,0,0,0,0,1,6050,NONE},
 {100,0,20,2,100,300,25,2,15920,2020},
 {10,2,7,0,0,0,0,64,LAST,NONE},
 {0,(1ULL<<62)-1,10,NONE,0,0,0,0,LAST,LAST},
 {10000,0,NONE-1000,1,0,0,0,0,LAST,LAST}
};
static word sat(wide a){return a>LAST?LAST:(word)a;}
static word filler(unsigned i){return 0xBAEA2749198234A5ULL*i+0x9327ee28976123ULL;}
static int check(const word *v,int known){
    word buf[317],clock[3]={21,v[2],22},keep[3]={31,v[3],32};
    wide remote=(wide)1000*v[1],wait=v[0],var=(wide)4*v[5];
    if(!wait || (remote && remote<wait)) wait=remote;
    wide base=(wide)v[4]+(var<1000?1000:var)+v[6];
    wide period=v[7]>=64 || base>LAST?LAST:(base<<v[7]);
    wide floor=(wide)3*sat(period);
    word idle=wait?sat((wide)v[2]+(floor>wait?floor:wait)):NONE;
    word ping=v[3]?sat((wide)v[2]+(wide)1000*v[3]):NONE;
    if(known&&(idle!=v[8]||ping!=v[9])) return 1;
    for(unsigned i=0;i<317;i++) buf[i]=filler(i);
    word *c=buf+1;
    c[0x910/8]=v[0]; c[0x7f8/8]=v[1]; c[0x8e0/8]=v[4];
    c[0x8e8/8]=v[5]; c[0x830/8]=v[6]; c[0x8f8/8]=v[7];
    if(quic_idle_reset(c,clock+1,keep+1)!=0) return 2;
    if(c[0x908/8]!=idle) return 3;
    if(c[0x928/8]!=ping) return 4;
    if(clock[0]!=21||clock[1]!=v[2]||clock[2]!=22||keep[0]!=31||keep[1]!=v[3]||keep[2]!=32) return 5;
    for(unsigned i=0;i<317;i++) {
        word wanted=filler(i);
        switch(i) {
        case 1+0x910/8: wanted=v[0]; break;
        case 1+0x7f8/8: wanted=v[1]; break;
        case 1+0x8e0/8: wanted=v[4]; break;
        case 1+0x8e8/8: wanted=v[5]; break;
        case 1+0x830/8: wanted=v[6]; break;
        case 1+0x8f8/8: wanted=v[7]; break;
        case 1+0x908/8: wanted=idle; break;
        case 1+0x928/8: wanted=ping; break;
        }
        if(buf[i]!=wanted)return 6;
    }
    return 0;
}
int run(void){
    static const word fields[8][4]={
      {0,1,100000,NONE},{0,10,MS,MS+1},{0,19,NONE-1000,NONE},
      {0,1,MS,MS+1},{0,333000,1000,NONE},{0,250,251,1ULL<<62},
      {0,25000,17,NONE},{0,16,17,64}};
    for(unsigned i=0;i<7;i++){int r=check(cases[i],1); if(r) return i*10+r;}
    for(unsigned i=0;i<65536;i++){
        word input[8];
        for(unsigned j=0;j<8;j++) input[j]=fields[j][(i>>(2*j))&3];
        int r=check(input,0); if(r)return 80+r;
    }
    return 0;
}
int main(void){return run();}
