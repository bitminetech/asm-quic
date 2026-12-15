typedef unsigned long long word;
#define NONE (~0ULL)
enum { H=4352, SZ=65536, NW=(H+SZ)/8, FREE=0x3c8/8, USED=0x3c0/8, GUARD=4 };
static volatile word mem[NW+2*GUARD], expected[NW+2*GUARD];
#define st (mem+GUARD)
#define spec (expected+GUARD)
#define at(pos) ((H+(pos))/8)
static void mark(unsigned off, unsigned order, int avail, word prev, word next) {
    unsigned i=at(off);
    spec[i]=order|((word)avail<<32);
    if(avail) {spec[i+1]=next;spec[i+2]=prev;}
}
static unsigned words;
static void init(unsigned top, int setup) {
    words=(H+(1U<<top))/8+2*GUARD;
    for(unsigned i=0;i<words;i++) expected[i]=0x8e5963149fb07602ULL ^ (word)i;
    spec[0]=H+(1ULL<<top);
    spec[0x3b0/8]=H;
    spec[0x3b8/8]=1ULL<<top;
    spec[USED]=0;
    for(unsigned i=0;i<64;i++) spec[FREE+i]=NONE;
    if(setup==0){
        spec[FREE+top]=0;
        mark(0,top,1,NONE,NONE);
    } else if(setup==1) {
        mark(0,top,0,0,0);
        spec[USED]=1ULL<<top;
    } else {
        unsigned k=top-2, len=1U<<k;
        mark(0,k,1,2*len,NONE);
        mark(len,k,0,0,0);
        mark(2*len,k,1,NONE,0);
        mark(3*len,k,0,0,0);
        spec[FREE+k]=2*len;
        spec[USED]=2*len;
    }
    for(unsigned i=0;i<words;i++)mem[i]=expected[i];
}
static word ref_alloc(word n) {
    unsigned want=6;
    while((1ULL<<want)-16<n){
        if((1ULL<<want)==spec[0x3b8/8])return 0;
        want++;
    }
    unsigned source=want;
    while(source<64&&spec[FREE+source]==NONE)source++;
    if(source==64)return 0;
    word off=spec[FREE+source];
    word successor=spec[at(off)+1];
    spec[FREE+source]=successor;
    if(successor!=NONE)spec[at(successor)+2]=NONE;
    for(unsigned k=want;k<source;k++) {
        word buddy=off+(1ULL<<k);
        mark(buddy,k,1,NONE,NONE);
        spec[FREE+k]=buddy;
    }
    mark(off,want,0,0,0);
    spec[USED]+=1ULL<<want;
    return H+off+16;
}
extern word quic_heap_alloc(word *,const word *,word *);
static int exercise(word n) {
    word target=ref_alloc(n);
    word out[3]={19,0xfefefefefefefefeULL,23}, req[3]={45,n,47};
    word result=quic_heap_alloc((word *)st,req+1,out+1);
    if(result!=0)return 1;
    if(out[1]!=target)return 2;
    if(out[0]!=19||out[2]!=23||req[0]!=45||req[1]!=n||req[2]!=47)return 3;
    for(unsigned i=0;i<words;i++)if(mem[i]!=expected[i])return 4;
    return 0;
}
int run(void){
    int r;
    for(unsigned top=6;top<=12;top++){
        for(unsigned layout=0; layout<(top<8 ? 2U:3U); layout++){
            for(unsigned n=0;n<=4097;n++){
                init(top,layout);
                if((r=exercise(n)))return r;
            }
            for(unsigned i=0;i<32;i++){
                init(top,layout);
                if((r=exercise(NONE-i)))return 10+r;
            }
            init(top,layout);
            for(unsigned i=0;i<65;i++) if((r=exercise(i%49)))return 20+r;
        }
    }
    const word requests[]={0,48,49,65520,65521,NONE-15,NONE};
    for(unsigned j=0;j<7;j++){
        init(16,0);
        if((r=exercise(requests[j])))return 30+r;
    }
    init(16,1);
    for(unsigned off=0;off<65536;off+=64)mark(off,6,0,0,0);
    mark(0,6,1,NONE,128);
    mark(128,6,1,0,NONE);
    spec[FREE+6]=0; spec[USED]=65536-128;
    for(unsigned i=0;i<words;i++)mem[i]=expected[i];
    for(unsigned j=0;j<3;j++)if((r=exercise(1)))return 40+r;
    return 0;
}
#ifdef __APPLE__
int main(void){return run();}
#endif
