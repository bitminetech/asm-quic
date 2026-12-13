typedef unsigned long long word;
typedef unsigned char byte;
enum { ROOM=7440, GUARD=16, MAX_OFFSET=63 };
struct area { byte left[GUARD]; word used; byte bytes[ROOM]; byte right[GUARD]; };
static volatile struct area buffer;
static _Alignas(8) volatile byte message[ROOM+MAX_OFFSET+GUARD];
struct input { word count, offset; };
struct guarded_input { word left; struct input descriptor; word right; };
/* ETHLIB ClientHello, retry, and SHA-256 message_hash for that ClientHello. */
static const byte client[]={1,0,0,192,3,3,203,52,236,177,231,129,99,186,28,56,198,218,203,25,106,109,255,162,26,141,153,18,236,24,162,239,98,131,2,77,236,231,0,0,6,19,1,19,3,19,2,1,0,0,145,0,0,0,11,0,9,0,0,6,115,101,114,118,101,114,255,1,0,1,0,0,10,0,20,0,18,0,29,0,23,0,24,0,25,1,0,1,1,1,2,1,3,1,4,0,35,0,0,0,51,0,38,0,36,0,29,0,32,153,56,29,229,96,228,189,67,210,61,142,67,90,125,186,254,179,192,110,81,193,60,174,77,84,19,105,30,82,154,175,44,0,43,0,3,2,3,4,0,13,0,32,0,30,4,3,5,3,6,3,2,3,8,4,8,5,8,6,4,1,5,1,6,1,2,1,4,2,5,2,6,2,2,2,0,45,0,2,1,1,0,28,0,2,64,1},retry[]={2,0,0,46,3,3,207,33,173,116,229,154,97,17,190,29,140,2,30,101,184,145,194,162,17,22,122,187,140,94,7,158,9,226,200,168,51,156,0,19,1,0,0,6,0,43,0,2,3,4},prefix[]={254,0,0,32,77,178,85,243,13,160,154,64,124,132,23,32,190,131,26,6,165,170,155,54,98,165,244,66,103,211,119,6,183,60,43,140};
static unsigned mode;
static byte expectedInput[sizeof message],prior[ROOM];
static inline byte initial(unsigned i) {return (byte)(17*i+53+(i>>7));}
static inline byte incoming(unsigned i) {return (byte)(103*i+97+(i>>3));}
extern word quic_append_in(word*,const byte*,const struct input*);
static int exercise(word used,word n,unsigned shift){
    for(unsigned i=0;i<sizeof message;i++)expectedInput[i]=incoming(i);
    expectedInput[shift]=20;
    expectedInput[shift+1]=(n-4)>>16;expectedInput[shift+2]=(n-4)>>8;expectedInput[shift+3]=n-4;
    if(mode)for(unsigned i=0;i<n;i++)expectedInput[shift+i]=mode==1?client[i]:retry[i];
    for(unsigned i=0;i<sizeof message;i++)message[i]=expectedInput[i];
    volatile struct guarded_input arg={12345,{n,shift},67890};
    int fits=used<=ROOM && n<=ROOM-used;
    buffer.used=used;
    for(unsigned i=0;i<GUARD;i++){ buffer.left[i]=(byte)(i+10); buffer.right[i]=(byte)(i+40); }
    for(unsigned i=0;i<ROOM;i++)buffer.bytes[i]=prior[i]=(mode==2 && i<36)?prefix[i]:initial(i);
    word result=quic_append_in((word*)&buffer.used,(const byte*)message,(const struct input*)&arg.descriptor);
    if(result!=(word)!fits)return 1;
    if(buffer.used!=(fits?used+n:used))return 2;
    for(unsigned i=0;i<GUARD;i++)if(buffer.left[i]!=i+10||buffer.right[i]!=i+40)return 3;
    if(arg.left!=12345||arg.descriptor.count!=n||arg.descriptor.offset!=shift||arg.right!=67890)return 4;
    for(unsigned i=0;i<ROOM;i++){
        byte expected=fits && i>=used && i-used<n ? expectedInput[shift+(unsigned)(i-used)] : prior[i];
        if(buffer.bytes[i]!=expected)return 5;
    }
    for(unsigned i=0;i<sizeof message;i++)if(message[i]!=expectedInput[i])return 6;
    return 0;
}
int run(void){
    for(unsigned used=0;used<=ROOM;used++){
        unsigned shift=used%8, n=ROOM-used>=4?ROOM-used:4;
        int r=exercise(used,n,shift);if(r)return r;
        r=exercise(used,n+1,shift);if(r)return 10+r;
        r=exercise(used,4,shift);if(r)return 20+r;
        r=exercise(used,5,shift);if(r)return 30+r;
    }
    for(unsigned i=0;i<8;i++){
        mode=0;
        int r=exercise(ROOM+1,4,i);if(r)return 40+r;
        r=exercise(~(word)0,5,i);if(r)return 50+r;
        mode=1;r=exercise(0,sizeof client,i);if(r)return 60+r;
        mode=2;r=exercise(sizeof prefix,sizeof retry,i);if(r)return 70+r;
    }
    for(unsigned offset=MAX_OFFSET-7;offset<=MAX_OFFSET;offset++){
        mode=0;
        int r=exercise(0,ROOM,offset);if(r)return 80+r;
        r=exercise(1,ROOM,offset);if(r)return 90+r;
        mode=1;r=exercise(0,sizeof client,offset);if(r)return 100+r;
        mode=2;r=exercise(sizeof prefix,sizeof retry,offset);if(r)return 110+r;
    }
    return 0;
}
#ifdef __APPLE__
int main(void){return run();}
#endif
