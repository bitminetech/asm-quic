typedef unsigned long long word;
#define NONE (~0ULL)
enum { H=4352, SZ=65536, NW=(H+SZ)/8, FREE=968/8, USED=960/8, G=4 };
static volatile word mem[NW+2*G], oracle[NW+2*G];
static unsigned words, top, count;
static unsigned orders[1024], offsets[1024], sequence[1024];
static unsigned seed=285482671;
static unsigned nextnum(void) {seed=1664525*seed+1013904223; return seed>>7;}
#define st (mem+G)
#define spec (oracle+G)
#define at(pos) ((H+(pos))/8)
static void reset(unsigned order) {
    top=order; count=0; words=(H+(1U<<top))/8+2*G;
    for(unsigned i=0;i<words;i++)oracle[i]=0x4b8f6125ffe02d21ULL^((word)i<<32)^i;
    spec[0]=H+(1U<<top); spec[944/8]=H; spec[952/8]=1U<<top; spec[USED]=0;
    for(unsigned j=0;j<64;j++)spec[FREE+j]=NONE;
}
static void insert(unsigned off, unsigned k) {
    word head=spec[FREE+k];
    spec[at(off)]=(1ULL<<32)|k;
    spec[at(off)+1]=head;
    spec[at(off)+2]=NONE;
    if(head!=NONE)spec[at(head)+2]=off;
    spec[FREE+k]=off;
}
static void allocBlock(unsigned off, unsigned k) {
    spec[at(off)]=k;
    spec[USED]+=1U<<k;
    orders[count]=k; offsets[count++]=off;
}
static void partition(unsigned off,unsigned k) {
    if(k==6 || nextnum()%5==0) { allocBlock(off,k);return; }
    unsigned half=1U<<(k-1);
    partition(off,k-1); partition(off+half,k-1);
}
static void release(unsigned off,unsigned k){
    spec[USED]-=1U<<k;
    while(k<top){
        unsigned size=1U<<k;
        unsigned partner=(off/size%2)?off-size:off+size;
        if(spec[at(partner)]!=((1ULL<<32)|k))break;
        word before=spec[at(partner)+2],after=spec[at(partner)+1];
        if(before==NONE)spec[FREE+k]=after;
        else spec[at(before)+1]=after;
        if(after!=NONE)spec[at(after)+2]=before;
        spec[at(partner)]=k;
        if(partner<off)off=partner;
        k++;
    }
    insert(off,k);
}
extern word quic_heap_free(word *, const word *);
static int exercise(unsigned off,unsigned k){
    word payload=k? H+off+16:0;
    word req[3]={0x7777777777777777ULL,payload,23};
    if(k)release(off,k);
    word status=quic_heap_free((word *)st,req+1);
    if(status)return 1;
    if(req[0]!=0x7777777777777777ULL||req[1]!=payload||req[2]!=23)return 2;
    for(unsigned i=0;i<words;i++)if(mem[i]!=oracle[i])return 3;
    return 0;
}
static int check(void) {
    for(unsigned i=0;i<words;i++)mem[i]=oracle[i];
    int r=exercise(0,0); if(r)return r;
    for(unsigned i=0;i<count;i++){
        unsigned j=sequence[i];
        if((r=exercise(offsets[j],orders[j])))return 10+r;
    }
    if(spec[USED] || spec[FREE+top] || spec[at(0)]!=((1ULL<<32)|top))return 20;
    return exercise(0,0);
}
int run(void) {
    int r;
    for(unsigned k=6;k<=16;k++){
        for(unsigned q=0;q<4;q++){
            reset(k);
            for(unsigned off=0; off<(1U<<k);off+=64)allocBlock(off,6);
            for(unsigned i=0;i<count;i++)sequence[i]=q==0?i:q==1?count-1-i:q==2?(2*i)%count+(2*i)/count:i;
            if(q==3)for(unsigned i=count;i>1;i--){
                unsigned j=nextnum()%i, tmp=sequence[j];sequence[j]=sequence[i-1];sequence[i-1]=tmp;
            }
            if((r=check()))return r;
        }
    }
    for(unsigned trial=0;trial<640;trial++){
        reset(6+trial%8); partition(0,top);
        for(unsigned i=0;i<count;i++)sequence[i]=i;
        for(unsigned i=count;i>1;i--){
            unsigned j=nextnum()%i, tmp=sequence[j];sequence[j]=sequence[i-1];sequence[i-1]=tmp;
        }
        if((r=check()))return r+30;
    }
    return 0;
}
#ifdef __APPLE__
int main(void){return run();}
#endif
