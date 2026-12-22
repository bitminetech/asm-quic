import Proofs.QuicInstallKeysRISCV64Calls
import Proofs.QuicInstallKeysRISCV64Flag
noncomputable section
namespace Quic.InstallKeys.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.InstallKeys.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

open Quic.HkdfExtract (atByte within)
variable {v : RAMMachine} {k : Direction} {done : List UInt8}


attribute [local irreducible] material Quic.DeriveKeys.reference

theorem enough : 272 + (more p base s [] .rx).length = Direction.tx.start := by
  unfold more next
  rw [List.length_append,size]
  rfl

theorem finished (p : Placement) (base : Address) (s : RAMMachine) :
    more p base s (more p base s [] .rx) .tx = (reference (input (pointers base s) (view p s).byteAt)).keys :=
  congrArg (fun a => a ++ material (input (pointers base s) (view p s).byteAt) .tx)
    (List.nil_append (material (input (pointers base s) (view p s).byteAt) .rx))

def initialLog (base sp addr role : Address) :=
  ([quiet base 0] ++ (List.range 13).map (spillEvent base sp)) ++
    (startLog base addr ++ (selectLog base role ++ rxLog base))

theorem initialBound (base sp addr role : Address) : (initialLog base sp addr role).length ≤ 27 := by
  unfold initialLog selectLog
  split
  · exact Nat.le_refl 27
  · exact (by decide : 25 ≤ 27)

theorem initialPath (e : Entry p base s perm) :
    ∃ u, Path base s (initialLog base (stack s) (roleAt s) (role (pointers 0 s) (view p s).byteAt)) u ∧
      Ready p base s u .rx [] := by
  obtain ⟨_,path,h⟩ := pushAll e (Nat.le_refl 13)
  obtain ⟨_,head,r⟩ := start e h
  obtain ⟨_,sel,k,pos,src⟩ := selectPath e r
  obtain ⟨_,call,q⟩ := rxPath e k pos src
  exact ⟨_,path.trans (head.trans (sel.trans call)),q⟩

def trace (base sp addr role flags : Address) (rx tx : Quic.DeriveKeys.RISCV64.Trace) : Trace :=
  ⟨initialLog base sp addr role,rx,txLog base,tx,flagLog base flags ++ restoreLog base sp⟩

theorem complete (e : Entry p base s perm) {x y} {b c : RAMMachine}
    (head : Path base s (initialLog base (stack s) (roleAt s) (role (pointers 0 s) (view p s).byteAt)) t)
    (rx : Call p base t b perm x) (middle : Path base b (txLog base) c)
    (tx : Call p base c u perm y)
    (h : Returned p base s u .tx done) (eq : done = (reference (input (pointers base s) (view p s).byteAt)).keys) :
    Run p base s perm (trace base (stack s) (roleAt s) (role (pointers 0 s) (view p s).byteAt) (flagsAt s) x y) := by
  subst done
  obtain ⟨_,path,ready⟩ := flagPath e h
  obtain ⟨out,last,post⟩ := restorePath e ready
  exact ⟨t,b,c,u,out,head,initialBound _ _ _ _,rx,middle,rfl,tx,path.trans last,rfl,post⟩

theorem equal (base : Address) : EqualAt base := by
  rintro p s t ra rb ⟨e,g⟩ ⟨f,j⟩ pub
  obtain ⟨a,head,r⟩ := initialPath e
  obtain ⟨b,head',r'⟩ := initialPath f
  obtain ⟨rx,c,d,ca,cb,h,h'⟩ := pair e f g j pub r r' rfl rfl
  obtain ⟨u,mid,q⟩ := txPath e h.toHeld h.pos
  obtain ⟨v,mid',q'⟩ := txPath f h'.toHeld h'.pos
  obtain ⟨tx,l,m,ia,ib,i,i'⟩ := pair e f g j pub q q' enough enough
  refine ⟨_,complete e head ca mid ia i (finished p base s),?_⟩
  obtain ⟨sp,owner,index,left,right,_,value⟩ := pub
  have same : pointers 0 s = pointers 0 t := by simp only [pointers,owner,index,left,right]
  have loc : flagsAt s = flagsAt t := congrArg record same
  rw [loc,value,stack,sp,roleAt,owner]
  exact complete f head' cb mid' ib i' (finished p base t)

#print axioms equal
end Quic.InstallKeys.RISCV64
