typedef unsigned long long word;
enum { CONN=1480, STREAM=4000, HEAP=4352, RING=HEAP+16, SIZE=HEAP+65536, G=4, NW=SIZE/8+G*2 };
static volatile word buf[NW],spec[NW];
#define base (buf+G)
#define expected (spec+G)
#define conn (expected+CONN/8)
static unsigned seed=282417;
static unsigned pick(void){seed=seed*1664525U+1013904223U;return seed>>7;}
extern word quic_crypto_unacked(const word *,const word *,word *);
static int one(unsigned cap,unsigned head,unsigned count,unsigned phase,unsigned space){
    for(unsigned i=0;i<NW;i++)spec[i]=0x4c58d7ee976a45d1ULL^((word)i*104729);
    expected[0]=SIZE;expected[1]=1;
    expected[912/8]=CONN;expected[920/8]=1;expected[928/8]=STREAM;expected[936/8]=1;
    expected[944/8]=HEAP;expected[952/8]=65536;expected[960/8]=65536;
    for(unsigned i=0;i<64;i++)expected[968/8+i]=~0ULL;
    expected[HEAP/8]=16;
    conn[0]=0x100000001ULL;conn[2192/8]=cap?RING:0;conn[2200/8]=cap;conn[2208/8]=head;conn[2216/8]=count;
    for(unsigned k=0;k<3;k++)conn[(344+496*k+384)/8]=phase==0?0:phase==10?0xffffffffffffULL:3000+k*100;
    word least=conn[(344+496*space+384)/8];
    for(unsigned j=0;j<cap;j++){
        volatile word *rec=expected+(RING+((head+j)%cap)*128)/8;
        unsigned which=phase==1?(space+1)%3:(phase==2||phase>=8)?space:pick()%3;
        unsigned live=phase==3?0:(phase==2||phase>=8)?1:pick()%2;
        unsigned n=phase==4?0:(phase==2||phase>=8)?6:pick()%7;
        if(j>=count){which=space;live=1;n=6;}
        rec[0]=j;rec[1]=100+j;
        rec[2]=1200+((word)which<<16)+((word)(live+2)<<24)+((word)n<<32);
        for(unsigned k=0;k<6;k++){
            unsigned crypto=(k>=n||j>=count||phase==2||pick()%2==0);
            word off=(k>=n||j>=count)?0:((phase==2||phase>=8)?(phase==8?5000+j*16+k:phase==9?((j==count-1&&k==5)?0:10):phase==10?0xfffffffffff0ULL-j*8-k:2900-j*8-k):pick()%2950);
            rec[3+2*k]=(crypto?1:2)|((word)pick()<<8);
            rec[4+2*k]=((word)(1+pick()%48)<<48)|off;
            if(j<count && live && which==space && k<n && crypto && off<least)least=off;
        }
    }
    for(unsigned i=0;i<NW;i++)buf[i]=spec[i];
    word input[4]={11,CONN,space,17},out[3]={19,~0ULL,23};
    word status=quic_crypto_unacked((const word *)base,input+1,out+1);
    if(status)return 1;
    if(out[1]!=least)return 2;
    if(out[0]!=19||out[2]!=23||input[0]!=11||input[1]!=CONN||input[2]!=space||input[3]!=17)return 3;
    for(unsigned i=0;i<NW;i++)if(buf[i]!=spec[i])return 4;
    return 0;
}
int run(void){
    for(unsigned phase=0;phase<11;phase++)for(unsigned space=0;space<3;space++){
        int r=one(0,0,0,phase,space);if(r)return r;
    }
    for(unsigned cap=16;cap<19;cap++)for(unsigned head=0;head<cap;head++)
    for(unsigned n=0;n<=cap;n++)for(unsigned phase=0;phase<11;phase++)
    for(unsigned space=0;space<3;space++){
        int r=one(cap,head,n,phase,space);if(r)return r;
    }
    return 0;
}
#ifdef __APPLE__
int main(void){return run();}
#endif
