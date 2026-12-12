typedef unsigned long long word;
typedef unsigned char byte;
extern word quic_der_wrap(const byte*,const word*,byte*,word*);
enum { N=65536, GUARD=24 };
static volatile byte __attribute__((aligned(8))) data[N+64],dst[N+64];
static inline byte source(unsigned i){return (byte)(i*135+51+(i>>9));}
static inline byte fill(unsigned i){return (byte)(i*43+71);}
static int one(word tag,unsigned n,unsigned shift){
    unsigned head=n<128?2:n<256?3:4;
    unsigned a=GUARD+(shift&7),b=GUARD+((shift>>3)&7);
    for(unsigned i=0;i<n+64;i++)dst[i]=fill(i);
    word padded=tag|0xabcd12233445aa00ULL;
    word request[6]={32,padded,n,a,b,55},written[3]={92,~0ULL,126};
    word status=quic_der_wrap((const byte*)data,request+1,(byte*)dst,written+1);
    if(status||written[1]!=head+n)return 1;
    if(written[0]!=92||written[2]!=126||request[0]!=32||request[1]!=padded||request[2]!=n||request[3]!=a||request[4]!=b||request[5]!=55)return 2;
    if(dst[b]!=(byte)tag||dst[b+head-1]!=(byte)n)return 3;
    if(head>=3&&dst[b+1]!=126+head)return 4;
    if(head==4&&dst[b+2]!=(byte)(n>>8))return 5;
    for(unsigned i=0;i<n+64;i++){
        if(data[i]!=source(i))return 6;
        if(i<b||i>=b+head+n){if(dst[i]!=fill(i))return 7;}
        else if(i>=b+head&&dst[i]!=source(a+i-b-head))return 8;
    }
    return 0;
}
int run(void){
    const unsigned sizes[]={0,1,2,3,7,8,9,15,16,17,31,32,33,63,64,65,126,127,128,129,253,254,255,256,257,510,511,512,513,1023,1024,1025,4095,4096,4097,16383,16384,32767,32768,65534,65535};
    const word tags[]={3,4,6,48,163};
    for(unsigned i=0;i<N+64;i++)data[i]=source(i);
    for(unsigned j=0;j<sizeof(sizes)/sizeof(sizes[0]);j++)for(unsigned k=0;k<5;k++)
    for(unsigned shift=0;shift<64;shift++){
        int r=one(tags[k],sizes[j],shift);if(r)return r;
    }
    for(unsigned tag=1;tag<256;tag++)if((tag&31)!=31){
        int r=one(tag,tag,(tag*11)%64);if(r)return 20+r;
    }
    for(unsigned n=0;n<=2048;n++){
        int r=one(tags[n%5],n,n%8);if(r)return 10+r;
    }
    return 0;
}
#ifdef __APPLE__
int main(void){return run();}
#endif
