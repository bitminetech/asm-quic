import Proofs.QuicNextRxKeysRISCV64Equal
import Expected.QuicAppKeysRISCV64Invoke
noncomputable section
namespace Quic.NextRxKeys.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.NextRxKeys.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

open Quic.HkdfExtract (atByte within)
variable {v : RAMMachine}



def Sustained (p : Placement) (base : Address) (s : RAMMachine) (perm : Native.Rights) (log : Trace) :=
  ∃ out, RunTo p base s out perm log

theorem sustain (e : Entry p base s perm) {x y} {b c : RAMMachine}
    (head : Path base s (initialLog base (stack s) (roleAt s) (role (pointers 0 s) (view p s).byteAt)) t)
    (rx : Update p base t b perm x) (middle : Path base b (txLog base) c)
    (tx : Call p base c u perm y)
    (h : Returned p base s u) :
    Sustained p base s perm (trace base (stack s) (roleAt s) (role (pointers 0 s) (view p s).byteAt) (hpAt s) (target s) x y) := by
  obtain ⟨_,path,ready⟩ := hpPath e h
  obtain ⟨out,last,post⟩ := restorePath e ready
  exact ⟨out,⟨t,b,c,u,head,initialBound _ _ _ _,rx,middle,rfl,tx,path.trans last,rfl,post⟩⟩

theorem equalSustained (base : Address) : ∀ p s t ra rb, Entry p base s ra ∧ Grants p base s ra →
    Entry p base t rb ∧ Grants p base t rb → Public p s t →
    ∃ log, Sustained p base s ra log ∧ Sustained p base t rb log := by
  rintro p s t ra rb ⟨e,g⟩ ⟨f,j⟩ pub
  obtain ⟨a,head,r⟩ := initialPath e
  obtain ⟨b,head',r'⟩ := initialPath f
  obtain ⟨rx,c,d,ca,cb,h,h'⟩ := firstPair e f g j pub r r'
  obtain ⟨u,mid,q⟩ := txPath e h
  obtain ⟨v,mid',q'⟩ := txPath f h'
  obtain ⟨tx,l,m,ia,ib,i,i'⟩ := secondPair e f g j pub q q'
  refine ⟨_,sustain e head ca mid ia i,?_⟩
  obtain ⟨sp,owner,_,value⟩ := pub
  have loc : hpAt s = hpAt t := by simp only [hpAt,hp,pointers,owner]
  have dstEq : target s = target t := by simp only [target,dstAt,dst,pointers,owner]
  rw [loc,dstEq,value,stack,sp,roleAt,owner]
  exact sustain f head' cb mid' ib i'

#print axioms equalSustained

end Quic.NextRxKeys.RISCV64
