import Proofs.QuicNextRxKeysRISCV64Select
import Proofs.QuicNextRxKeysRISCV64First
import Proofs.QuicNextRxKeysRISCV64Second
import Proofs.QuicNextRxKeysRISCV64Calls
import Proofs.QuicNextRxKeysRISCV64End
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


def initialLog (base sp addr role : Address) :=
  ([quiet base 0] ++ (List.range 13).map (spillEvent base sp)) ++
    (selectLog base addr role ++ rxLog base)

theorem initialBound (base sp addr role : Address) : (initialLog base sp addr role).length ≤ 26 := by
  unfold initialLog selectLog
  split
  · exact Nat.le_refl 26
  · exact (by decide : 25 ≤ 26)

theorem initialPath (e : Entry p base s perm) :
    ∃ u, Path base s (initialLog base (stack s) (roleAt s) (role (pointers 0 s) (view p s).byteAt)) u ∧
      First p base s u := by
  obtain ⟨_,path,h⟩ := pushAll e (Nat.le_refl 13)
  obtain ⟨_,sel,k,mem,pos,src⟩ := selectPath e h
  obtain ⟨_,call,q⟩ := rxPath e k mem pos src
  exact ⟨_,path.trans (sel.trans call),q⟩

def trace (base sp addr role hp out : Address) (rx : Quic.ExpandLabel.RISCV64.Trace) (tx : Quic.DeriveKeys.RISCV64.Trace) : Trace :=
  ⟨initialLog base sp addr role,rx,txLog base,tx,hpLog base hp out ++ restoreLog base sp⟩

theorem complete (e : Entry p base s perm) {x y} {b c : RAMMachine}
    (head : Path base s (initialLog base (stack s) (roleAt s) (role (pointers 0 s) (view p s).byteAt)) t)
    (rx : Update p base t b perm x) (middle : Path base b (txLog base) c)
    (tx : Call p base c u perm y)
    (h : Returned p base s u) :
    Run p base s perm (trace base (stack s) (roleAt s) (role (pointers 0 s) (view p s).byteAt) (hpAt s) (target s) x y) := by
  obtain ⟨_,path,ready⟩ := hpPath e h
  obtain ⟨out,last,post⟩ := restorePath e ready
  exact ⟨t,b,c,u,out,head,initialBound _ _ _ _,rx,middle,rfl,tx,path.trans last,rfl,post⟩

theorem equal (base : Address) : EqualAt base := by
  rintro p s t ra rb ⟨e,g⟩ ⟨f,j⟩ pub
  obtain ⟨a,head,r⟩ := initialPath e
  obtain ⟨b,head',r'⟩ := initialPath f
  obtain ⟨rx,c,d,ca,cb,h,h'⟩ := firstPair e f g j pub r r'
  obtain ⟨u,mid,q⟩ := txPath e h
  obtain ⟨v,mid',q'⟩ := txPath f h'
  obtain ⟨tx,l,m,ia,ib,i,i'⟩ := secondPair e f g j pub q q'
  refine ⟨_,complete e head ca mid ia i,?_⟩
  obtain ⟨sp,owner,_,value⟩ := pub
  have loc : hpAt s = hpAt t := by simp only [hpAt,hp,pointers,owner]
  have dstEq : target s = target t := by simp only [target,dstAt,dst,pointers,owner]
  rw [loc,dstEq,value,stack,sp,roleAt,owner]
  exact complete f head' cb mid' ib i'

#print axioms equal

end Quic.NextRxKeys.RISCV64
