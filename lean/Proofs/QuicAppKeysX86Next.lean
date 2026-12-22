import Expected.QuicAppKeysX86Invoke
import Proofs.QuicNextRxKeysX86Equal
namespace Quic.NextRxKeys.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.NextRxKeys.Registered
open Quic.MessageHash (offset)
open Quic.HkdfExtract (atByte within)
open Quic.ExpandLabel.X86_64 (OS)
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {base : Val} {s t u v : Cpu} {a : Val} {os : OS}



def Sustained (os : OS) (base : Val) (s : Cpu) (log : Trace) :=
  ∃ out, RunTo os base s out log

theorem sustain (e : Entry base s) {x y} {b c d : Cpu}
    (choose : Path base (afterPush .currentUnix s 6)
      (selectLog base s.regs.rbx (role (pointers base s) s.mem.read)) d)
    (head : Path base d (rxLog base s.regs.rsp) t)
    (rx : Update os base t b x) (middle : Path base b (txLog base s.regs.rsp) c)
    (tx : Call os base c u y) (h : Returned base s u) :
    Sustained os base s (trace base s.regs.rsp s.regs.rbx (role (pointers base s) s.mem.read) x y) := by
  obtain ⟨w,path,ready,endPtr,post⟩ := hpPath e h
  obtain ⟨out,last,mem,sp,pc,live,ret,regs⟩ := restorePath e ready
  refine ⟨out,?_⟩
  refine ⟨t,b,c,u,((savePath e 6 (by decide)).trans choose).trans head,?_,
    rx,middle,rfl,tx,path.trans last,rfl,live,pc,sp,ret.trans endPtr,regs,?_⟩
  · simp only [trace,selectLog,List.length_append]
    split
    · exact Nat.le_refl 18
    · exact (by decide : 17 ≤ 18)
  · rw [mem];exact post

theorem equalSustained (os : OS) (base : Val) : ∀ s t,
    Entry base s ∧ Grants os base s → Entry base t ∧ Grants os base t →
    Public s t → ∃ log, Sustained os base s log ∧ Sustained os base t log := by
  rintro s t ⟨e,g⟩ ⟨f,j⟩ pub
  obtain ⟨_,choose,m⟩ := selectPath e
  obtain ⟨_,choose',m'⟩ := selectPath f
  obtain ⟨a,head,r⟩ := rxPath e m
  obtain ⟨b,head',r'⟩ := rxPath f m'
  obtain ⟨rx,c,d,ca,cb,h,h'⟩ := firstPair e f g j pub r r'
  obtain ⟨u,mid,q⟩ := txPath e h
  obtain ⟨v,mid',q'⟩ := txPath f h'
  obtain ⟨tx,l,n,ia,ib,i,i'⟩ := secondPair e f g j pub q q'
  refine ⟨_,sustain e choose head ca mid ia i,?_⟩
  obtain ⟨sp,conn,_,value⟩ := pub
  rw [wordRead,wordRead] at value
  have roleEq : role (pointers base s) s.mem.read = role (pointers base t) t.mem.read := value
  rw [sp,conn,roleEq]
  exact sustain f choose' head' cb mid' ib i'

#print axioms equalSustained
end Quic.NextRxKeys.X86_64
