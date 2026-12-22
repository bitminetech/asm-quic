import Proofs.QuicExpandLabelRISCV64Loops
noncomputable section
namespace Quic.ExpandLabel.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.ExpandLabel.Registered
open Quic.HkdfExtract (within atByte Stack Delta inside)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {tag next v x y src : Address}

def copyLog (base sp : Address) (l : Address) (src : Address) (i off len : Nat) :=
  spillLog base sp i ++ (checkLog base i ++
    if mask l src off ≠ 0 then slowLog base sp l src i off len else fastLog base sp l src i off len)

theorem copyLength (base sp : Address) (l : Address) (src : Address) (i off len : Nat) (h : len ≤ 64) :
    (copyLog base sp l src i off len).length ≤ 470 := by
  unfold copyLog
  split <;> simp only [spillLog,checkLog,fastLog,frontLog,coreLog,slowLog,testLog,
    List.length_append,List.length_cons,List.length_nil,byteLength,wordLength] <;> omega

structure Copied (tag : Address) (p : Placement) (base src : Address) (s t u : RAMMachine) (pc off len : Nat) : Prop where
  pos : At p base s u pc
  held : Held tag p s u
  last : HasWord u 10 (cursor (stack s) (off+len))
  changed : ∃ v : RAMMachine, Delta (stack s) 576 16 (view p t).byteAt (view p v).byteAt ∧
    ∀ a, Apart s off len a → (view p u).byteAt a = (view p v).byteAt a
  bytes : ∀ j < len, (view p u).byteAt (cursor (stack s) (off+j)) = (view p t).byteAt (offset src j)

theorem copy (e : Entry p base s perm) (q : Site i) (span : ReadSpan p s src off len)
    (h : CopyArgs tag p base src s t i off len) :
    ∃ u, Path base t (copyLog base (stack s) (stack s) src i off len) u ∧
      Copied tag p base src s t u (i+78) off len := by
  obtain ⟨v,a,f,same⟩ := spill e q h
  obtain ⟨w,b,g,mem⟩ := check e q f
  have reach : ∃ u, Path base w
      (if mask (stack s) src off ≠ 0 then slowLog base (stack s) (stack s) src i off len
       else fastLog base (stack s) (stack s) src i off len) u ∧
      At p base s u (i+78) ∧ Keep tag p src s w u off len ∧ HasWord u 10 (cursor (stack s) (off+len)) := by
    split
    next ne => rw [if_pos ne] at g;exact slow e q g span ne
    next eq => rw [if_neg eq] at g;exact fast e q g span (Classical.byContradiction eq)
  obtain ⟨u,c,pos,keep,last⟩ := reach
  have viewEq : view p w = view p v := by unfold view;rw [mem]
  refine ⟨u,a.trans (b.trans c),pos,keep.held,last,
    ⟨w,by rw [viewEq];exact same,keep.changed⟩,?_⟩
  intro j hj
  exact (keep.filled j hj).trans (by rw [viewEq];exact same _ (span.source j hj))

#print axioms copy
end Quic.ExpandLabel.RISCV64
