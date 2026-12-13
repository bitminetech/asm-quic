typedef unsigned long long word;
typedef unsigned char byte;
extern word quic_conn_find_odcid(const word*,const word*,const word*,const word*,const word*,word*);
enum { BASE=1480, STRIDE=2520, COUNT=41, CID=232 };
static word node[(BASE+STRIDE*COUNT+16)/8];
static word id[4],addr[4],query[4];
static inline void setup(unsigned idx,word n,word socket,unsigned mode){
    word *slot=node+(BASE+STRIDE*idx)/8;
    slot[0]=(mode==1?0ULL:1ULL<<32)|0x7722;
    slot[1]=mode==2?2:1;
    slot[2]=mode==3?0:1;
    slot[4]=socket^(mode==4?1ULL<<62:0);
    for(unsigned j=0;j<4;j++)slot[5+j]=addr[j];
    slot[CID/8]=mode==5?n^1:n;
    for(unsigned j=0;j<3;j++)slot[CID/8+1+j]=id[j];
    byte *stored=(byte*)slot+CID+8;
    if(mode>=6&&mode<38)((byte*)slot)[40+mode-6]^=129;
    if(mode>=38&&mode<58)stored[mode-38]^=0x40;
    for(unsigned j=slot[CID/8];j<24;j++)stored[j]=0;
}
static int one(unsigned len,unsigned i,unsigned mode){
    word n=len;
    word socket=0xaa55ee330000bbffULL+13*i+mode;
    word out[3]={34,~0ULL,65};
    for(unsigned j=0;j<4;j++){
        addr[j]=0xfdff9822223ac539ULL+73*j+i;
        id[j]=0x89df23a77eff0144ULL+33*j+mode;
    }
    query[0]=n;
    for(unsigned j=0;j<24;j++)((byte*)(query+1))[j]=j<n?((byte*)id)[j]:0;
    node[0]=sizeof(node);
    node[912/8]=BASE;
    node[920/8]=i+1;
    if(i>0)setup(i-1,n,socket,mode);
    setup(i,n,socket,0);
    unsigned expect=i>0&&mode==0?i-1:i;
    for(unsigned pass=0;pass<2;pass++){
        node[920/8]=i+1-pass;
        out[1]=~0ULL;
        word cap=32;
        word status=quic_conn_find_odcid(query,&socket,addr,node,&cap,out+1);
        word value=expect<i+1-pass?BASE+STRIDE*expect:0;
        if(status!=0||out[1]!=value)return 1+pass;
        if(out[0]!=34||out[2]!=65||node[912/8]!=BASE||node[920/8]!=i+1-pass)return 3;
        if(cap!=32||query[0]!=n)return 4;
    }
    node[920/8]=i+1;
    ((byte*)(query+1))[n]=1;
    word cap=32;out[1]=~0ULL;
    if(quic_conn_find_odcid(query,&socket,addr,node,&cap,out+1)||out[1])return 5;
    return 0;
}
int run(void){
    for(unsigned n=0;n<=20;n++)for(unsigned i=0;i<COUNT;i++)for(unsigned mode=0;mode<38+n;mode++){
        int r=one(n,i,mode);if(r)return r;
    }
    for(word i=0;i<32;i++){
        word socket=19,out[3]={21,~0ULL,44};
        if(quic_conn_find_odcid(query,&socket,addr,node,&i,out+1)!=1||out[1]!=~0ULL||out[0]!=21||out[2]!=44)return 6;
    }
    for(word i=21;i<=256;i++){
        query[0]=i==256?~0ULL:i;
        word socket=19,out=~0ULL,cap=32;
        if(quic_conn_find_odcid(query,&socket,addr,node,&cap,&out)||out)return 7;
    }
    return 0;
}
#ifdef __APPLE__
int main(void){return run();}
#endif
