typedef unsigned long long u64;
enum { G=4, N=3072, TOTAL=G+N+G };
static volatile u64 area[TOTAL], want[TOTAL];
#define p (area+G)
#define q (want+G)
extern u64 quic_action(u64 *,const u64 *,u64 *);
static int one(unsigned used,u64 kind,u64 bytes,unsigned rooms){
    unsigned cap=24+used+rooms;
    unsigned off=24+used;
    for(unsigned i=0;i<TOTAL;i++)want[i]=(0x643bd8e216720c95ULL*(1+i))^((u64)used<<32)^bytes;
    q[0]=cap;q[1]=24;q[2]=used;
    for(unsigned j=0;j+24<=used;j+=24){q[3+j/8]=24;q[4+j/8]=8;q[5+j/8]=12345+j;}
    for(unsigned i=0;i<TOTAL;i++)area[i]=want[i];
    u64 req[4]={0xbbaa,kind,bytes,0xabcd},out[3]={0xdd42,~0ULL,0xdd43};
    u64 status=quic_action((u64 *)p,req+1,out+1);
    if(status!=(rooms<bytes))return 1;
    if(status && out[1]!=~0ULL)return 5;
    if(!status){
        if(out[1]!=off)return 2;
        q[2]=used+bytes;
        q[off/8]=bytes;q[off/8+1]=kind;
        for(unsigned i=2;i<bytes/8;i++)q[off/8+i]=0;
    }
    if(out[0]!=0xdd42||out[2]!=0xdd43||req[0]!=0xbbaa||req[1]!=kind||req[2]!=bytes||req[3]!=0xabcd)return 3;
    for(unsigned i=0;i<TOTAL;i++)if(area[i]!=want[i])return 4;
    return 0;
}
int run(void){
    if(one(0,0x0123456789abcdefULL,16,16))return 11;
    if(one(24,7,40,48))return 12;
    if(one(16,9,24,24))return 13;
    if(one(16,9,24,23))return 14;
    if(one(0,3,16,0))return 15;
    if(one(0,1,~7ULL,56))return 16;
    if(one(16,2,24,25))return 17;
    const unsigned sizes[]={0,64,24,216,48,48,40,32,24,32,32};
    for(unsigned k=1;k<=10;k++){
        unsigned last=k==1?1264:k==7?16384:sizes[k];
        for(unsigned b=sizes[k];b<=last;b+=8){
            unsigned rooms[]={0,8,b-8,b-1,b,b+1,b+8,b+568};
            for(unsigned j=0;j<8;j++)for(unsigned u=0;u<=120;u+=24){
                int r=one(u,k,b,rooms[j]);if(r)return r;
            }
        }
    }
    return 0;
}
#ifdef __APPLE__
int main(void){return run();}
#endif
