import Proofs.QuicInstallKeysX86End
namespace Quic.InstallKeys.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.InstallKeys.Registered
open Quic.MessageHash (offset)
open Quic.HkdfExtract (atByte within)
open Quic.ExpandLabel.X86_64 (OS)
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {base : Val} {s t u v : Cpu} {a : Val} {os : OS} {k : Direction} {done : List UInt8}


def trace (base sp conn r loc : Val) (rx tx : Quic.DeriveKeys.X86_64.Trace) : Trace :=
  ⟨saveLog base sp 6 ++ startLog base sp ++ selectLog base sp conn r ++ rxLog base sp,
    rx,txLog base sp,tx,flagLog base loc ++ popLog base sp⟩

attribute [local irreducible] material Quic.DeriveKeys.reference

theorem enough : 272 + (more base s [] .rx).length = Direction.tx.start := by
  unfold more next
  rw [List.length_append,size]
  rfl

theorem finished (base : Val) (s : Cpu) :
    more base s (more base s [] .rx) .tx = (reference (input (pointers base s) s.mem.read)).keys :=
  congrArg (fun a => a ++ material (input (pointers base s) s.mem.read) .tx)
    (List.nil_append (material (input (pointers base s) s.mem.read) .rx))


theorem complete (e : Entry base s) {x y} {a b c d : Cpu}
    (start : Path base (afterPush .currentUnix s 6) (startLog base s.regs.rsp) a)
    (choose : Path base a (selectLog base s.regs.rsp s.regs.rbx (role (pointers base s) s.mem.read)) d)
    (head : Path base d (rxLog base s.regs.rsp) t)
    (rx : Call os base t b x) (middle : Path base b (txLog base s.regs.rsp) c)
    (tx : Call os base c u y)
    (h : Returned base s u .tx done) (eq : done = (reference (input (pointers base s) s.mem.read)).keys) :
    Run os base s (trace base s.regs.rsp s.regs.rbx (role (pointers base s) s.mem.read)
      (record (pointers base s)) x y) := by
  subst done
  obtain ⟨w,path,ready,endPtr,post⟩ := flagPath e h
  obtain ⟨out,last,mem,sp,pc,live,ret,regs⟩ := restorePath e ready
  refine ⟨t,b,c,u,out,(((savePath e 6 (by decide)).trans start).trans choose).trans head,?_,
    rx,middle,rfl,tx,path.trans last,rfl,live,pc,sp,ret.trans endPtr,regs,?_⟩
  · simp only [trace,selectLog,List.length_append]
    split
    · exact Nat.le_refl 18
    · exact (by decide : 16 ≤ 18)
  · rw [mem];exact post

theorem equal (os : OS) (base : Val) : EqualAt os base := by
  rintro s t ⟨e,g⟩ ⟨f,j⟩ pub
  obtain ⟨_,pre,w⟩ := allocate e
  obtain ⟨_,pre',w'⟩ := allocate f
  obtain ⟨_,choose,m⟩ := selectPath e w
  obtain ⟨_,choose',m'⟩ := selectPath f w'
  obtain ⟨a,head,r⟩ := rxPath e m
  obtain ⟨b,head',r'⟩ := rxPath f m'
  obtain ⟨rx,c,d,ca,cb,h,h'⟩ := pair e f g j pub r r' rfl rfl
  have len {s : Cpu} : (more base s [] .rx).length ≤ 96 := by
    unfold more next
    rw [List.length_append,size]
    decide
  obtain ⟨u,mid,q⟩ := txPath e h len
  obtain ⟨v,mid',q'⟩ := txPath f h' len
  obtain ⟨tx,l,n,ia,ib,i,i'⟩ := pair e f g j pub q q' enough enough
  refine ⟨_,complete e pre choose head ca mid ia i (finished base s),?_⟩
  obtain ⟨sp,idx,left,right,conn,_,value⟩ := pub
  have same : pointers base s = pointers base t := by simp only [pointers,conn,idx,left,right]
  rw [wordRead,wordRead] at value
  have roleEq : role (pointers base s) s.mem.read = role (pointers base t) t.mem.read := value
  rw [sp,conn,roleEq,same]
  exact complete f pre' choose' head' cb mid' ib i' (finished base t)

#print axioms equal
end Quic.InstallKeys.X86_64
