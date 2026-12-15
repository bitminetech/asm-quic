/* Independent buddy-heap oracle shared in structure with the receive tests.
 * Compare all bytes of state, guard words and borrowed inputs after each call. */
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
enum { STREAM=1536, FLAGS=(STREAM+48)/8, APP=(STREAM+64)/8,
       HEAD=(STREAM+72)/8, TAIL=(STREAM+80)/8, LOST=(STREAM+128)/8,
       RX=(STREAM+304)/8 };
extern word quic_stream_drop(word *,const word *);
extern word quic_stream_reset_local(word *,const word *,const word *);
extern word quic_on_stream_reset(const word *,word *);

static word payload(unsigned i) { return H+offsets[sequence[i]]+16; }

static void chain(unsigned head,unsigned start,unsigned end) {
    spec[head]=start==end?0:payload(start);
    for(unsigned i=start;i<end;i++) {
        unsigned p=payload(i)/8;
        spec[p]=i+1<end?payload(i+1):0;
        spec[p+1]=1+i%21;
        spec[p+2]=17+i;
    }
}
static int exercise(unsigned split,word flags,unsigned op){
    word req[]={0x7777777777777777ULL,STREAM,23};
    word key=((word)(op==3?8:7)<<32)|(op==4?8:0);
    word event[]={32,6,key,0xabcdef123456789ULL};
    spec[928/8]=STREAM;spec[936/8]=8;
    spec[STREAM/8]=(1ULL<<32)|7;
    spec[FLAGS]=flags;
    chain(HEAD,0,split);
    chain(RX,split,count);
    spec[TAIL]=split?payload(split-1):0;
    spec[LOST]=split?1:0;
    for(unsigned i=0;i<words;i++)mem[i]=oracle[i];
    if(op==1 || op==2)spec[APP]=event[3];
    if(!op || ((op==1 || op==2) && !(flags&2048))){
        if(op){
            spec[FLAGS]=(flags|2048|512|16384)&~12ULL;
            if(!(flags&256))spec[FLAGS]|=1024|256;
        }
        spec[HEAD]=spec[TAIL]=spec[LOST]=0;
        unsigned last=split;
        if(spec[FLAGS]&256){ spec[RX]=0; last=count; }
        for(unsigned i=0;i<last;i++)release(offsets[sequence[i]],orders[sequence[i]]);
    }
    word status=op==0?quic_stream_drop((word *)st,req+1):
        op==1?quic_stream_reset_local((word *)st,req+1,event+3):
        quic_on_stream_reset(event,(word *)st);
    if(status)return 1;
    if(req[0]!=0x7777777777777777ULL||req[1]!=STREAM||req[2]!=23)return 2;
    if(event[0]!=32||event[1]!=6||event[2]!=key||event[3]!=0xabcdef123456789ULL)return 3;
    for(unsigned i=0;i<words;i++)if(mem[i]!=oracle[i])return 4;
    return 0;
}
extern word quic_stream_advance(word *,const word *);
enum { BASE=(STREAM+88)/8, WRITTEN=(STREAM+96)/8, ACKED=(STREAM+112)/8,
       NACKS=(STREAM+200)/8, ACKS=(STREAM+208)/8 };

/* Vary the number of touching, stale and separated intervals independently
 * of the number of chunks. Include exact and partial final chunks. */
static int advance(unsigned split,unsigned scenario,unsigned fin) {
    word req[]={0x12345678abcdef00ULL,STREAM,0x7654321ULL};
    word origin=(scenario&1)?(1ULL<<48)-65536:0;
    spec[928/8]=STREAM;spec[936/8]=8;
    spec[FLAGS]=0x310020ULL;
    chain(HEAD,0,split);
    chain(RX,split,count);
    spec[TAIL]=split?payload(split-1):0;
    spec[BASE]=origin;
    word end=origin;
    for(unsigned i=0;i<split;i++)end+=spec[payload(i)/8+1];
    spec[WRITTEN]=end;
    word progress=scenario==0?origin:scenario==1?end:
        scenario==2&&split?end-1:origin+(end-origin)/2;
    spec[ACKED]=progress;
    unsigned n=0;
    if(scenario>=3){
        word cursor=origin+(scenario==3?progress-origin+1:0);
        while(n<6 && cursor<end) {
            word limit=(scenario==4 || n==5)?end:cursor+1+(end-origin)/9;
            if(limit>end)limit=end;
            spec[ACKS+2*n]=cursor;
            spec[ACKS+2*n+1]=limit;
            cursor=limit+1;
            n++;
        }
    }
    spec[NACKS]=((word)fin<<63)|0x2233445566778800ULL|n;
    for(unsigned i=0;i<words;i++)mem[i]=oracle[i];
    while(n && spec[ACKS]<=progress){
        if(spec[ACKS+1]>progress)progress=spec[ACKS+1];
        n--;
        for(unsigned j=0;j<2*n;j++)spec[ACKS+j]=spec[ACKS+j+2];
        spec[NACKS]--;
    }
    spec[ACKED]=progress;
    for(unsigned i=0;i<split;i++){
        word pos=payload(i)/8, stop=spec[BASE]+spec[pos+1];
        if(stop>progress)break;
        spec[BASE]=stop;
        spec[HEAD]=spec[pos];
        if(!spec[HEAD])spec[TAIL]=0;
        release(offsets[sequence[i]],orders[sequence[i]]);
    }
    if(fin && progress==end)spec[FLAGS]|=64;
    if(quic_stream_advance((word*)st,&req[1]))return 1;
    if(req[0]!=0x12345678abcdef00ULL || req[1]!=STREAM || req[2]!=0x7654321ULL)return 2;
    for(unsigned i=0;i<words;i++)if(mem[i]!=oracle[i])return 3;
    return 0;
}
static int check(void) {
    unsigned saved=words;
    static word start[NW+2*G];
    for(unsigned i=0;i<saved;i++)start[i]=oracle[i];
    word masks[]={0,256,12,2048,~0ULL,~(2048ULL|256ULL)};
    unsigned splits[]={0,count/3,count};
    for(unsigned op=0;op<5;op++)
        for(unsigned f=0;f<6;f++)
            for(unsigned k=0;k<3;k++){
                for(unsigned i=0;i<saved;i++)oracle[i]=start[i];
                int r=exercise(splits[k],masks[f],op);
                if(r)return 10*op+r;
            }
    for(unsigned k=0;k<3;k++)
        for(unsigned f=0;f<2;f++)
            for(unsigned a=0;a<6;a++){
                for(unsigned i=0;i<saved;i++)oracle[i]=start[i];
                int r=advance(splits[k],a,f);
                if(r)return 50+r;
            }
    return 0;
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
