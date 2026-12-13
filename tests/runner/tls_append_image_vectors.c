typedef unsigned long long word;
typedef unsigned char byte;
enum { ROOM=7440, GUARD=16 };
struct area { byte left[GUARD]; word used; byte bytes[ROOM]; byte right[GUARD]; };
static volatile struct area buffer;
_Alignas(8) static volatile byte message[ROOM+GUARD+16];
static inline byte initial(unsigned i) {return (byte)(17*i+53+(i>>7));}
static inline byte incoming(unsigned i) {return (byte)(103*i+97+(i>>3));}
extern word quic_tls_append(word*,const byte*,const word*);
static int exercise(word used,word n,unsigned shift){
    word arg[4]={12345,n,shift,67890};
    int fits=used<=ROOM && n<=ROOM-used;
    buffer.used=used;
    for(unsigned i=0;i<GUARD;i++){ buffer.left[i]=(byte)(i+10); buffer.right[i]=(byte)(i+40); }
    for(unsigned i=0;i<ROOM;i++)buffer.bytes[i]=initial(i);
    word result=quic_tls_append((word*)&buffer.used,(const byte*)message,arg+1);
    if(result!=(word)!fits)return 1;
    if(buffer.used!=(fits?used+n:used))return 2;
    for(unsigned i=0;i<GUARD;i++)if(buffer.left[i]!=i+10||buffer.right[i]!=i+40)return 3;
    if(arg[0]!=12345||arg[1]!=n||arg[2]!=shift||arg[3]!=67890)return 4;
    for(unsigned i=0;i<ROOM;i++){
        byte expected=fits && i>=used && i-used<n ? incoming(shift+(unsigned)(i-used)) : initial(i);
        if(buffer.bytes[i]!=expected)return 5;
    }
    for(unsigned i=0;i<sizeof message;i++)if(message[i]!=incoming(i))return 6;
    return 0;
}
int run(void){
    for(unsigned i=0;i<sizeof message;i++)message[i]=incoming(i);
    for(unsigned used=0;used<=ROOM;used++){
        unsigned shift=used%8;
        int r=exercise(used,ROOM-used,shift); if(r)return r;
        r=exercise(used,ROOM-used+1,shift); if(r)return 10+r;
        r=exercise(used,0,shift); if(r)return 20+r;
        r=exercise(used,(used*47+11)%257,shift); if(r)return 30+r;
    }
    for(unsigned i=0;i<32;i++){
        int r=exercise(ROOM+1+i,i,i%8); if(r)return 40+r;
        r=exercise(~(word)i,i+1,i%8); if(r)return 50+r;
    }
    for(unsigned shift=8;shift<16;shift++){
        int r=exercise(ROOM-1,1,shift); if(r)return 80+r;
        r=exercise(ROOM-1,2,shift); if(r)return 90+r;
        r=exercise(0,ROOM,shift); if(r)return 100+r;
        r=exercise(ROOM,0,shift); if(r)return 110+r;
    }
    int r=exercise(~(word)0,2,0);if(r)return 60+r;
    r=exercise(2,~(word)0,0);if(r)return 70+r;
    return 0;
}
#ifdef __APPLE__
int main(void){return run();}
#endif
