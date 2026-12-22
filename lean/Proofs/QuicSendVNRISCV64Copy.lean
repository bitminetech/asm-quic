import Proofs.QuicSendVNRISCV64Loops
noncomputable section
namespace Quic.SendVN.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.SendVN.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}

def copyLog (base sp : Address) (l : Layout) (src : Address) (i off len : Nat) :=
  spillLog base sp i ++ (checkLog base i ++
    if mask l src off ≠ 0 then slowLog base sp l src i off len else fastLog base sp l src i off len)

theorem copyLength (base sp : Address) (l : Layout) (src : Address) (i off len : Nat) (h : len ≤ 32) :
    (copyLog base sp l src i off len).length ≤ 240 := by
  unfold copyLog
  split <;> simp only [spillLog,checkLog,fastLog,frontLog,coreLog,slowLog,testLog,
    List.length_append,List.length_cons,List.length_nil,byteLength,wordLength] <;> omega

structure Copied (p : Placement) (base src : Address) (s t u : RAMMachine) (pc off len : Nat) : Prop where
  pos : At p base s u pc
  held : Held p s u (off = 24)
  last : HasWord u 10 (cursor (data p s) (off+len))
  changed : Changed (stackFree s) (cursor (data p s) off) len (view p t).byteAt (view p u).byteAt
  bytes : collect (view p u).byteAt (cursor (data p s) off) len = collect (view p s).byteAt src len

theorem copy (e : Entry p base s perm) (q : Site i) (span : ReadSpan p s src off len)
    (h : CopyArgs p base src s t i off len) :
    ∃ u, Path base t (copyLog base (stack s) (data p s) src i off len) u ∧
      Copied p base src s t u (i+70) off len := by
  obtain ⟨v,a,f,same⟩ := spill e q h
  obtain ⟨w,b,g,mem⟩ := check e q f
  have reach : ∃ u, Path base w
      (if mask (data p s) src off ≠ 0 then slowLog base (stack s) (data p s) src i off len
       else fastLog base (stack s) (data p s) src i off len) u ∧
      At p base s u (i+70) ∧ Keep p src s w u off len ∧ HasWord u 10 (cursor (data p s) (off+len)) := by
    split
    next ne => rw [if_pos ne] at g;exact slow e q g span ne
    next eq => rw [if_neg eq] at g;exact fast e q g span (Classical.byContradiction eq)
  obtain ⟨u,c,pos,keep,last⟩ := reach
  refine ⟨u,a.trans (b.trans c),pos,keep.held,last,?_,?_⟩
  · intro x hx out
    have viewEq : view p w = view p v := by unfold view;rw [mem]
    exact (keep.changed x hx out).trans (by rw [viewEq];exact same _ hx)
  · apply transferred
    intro j hj
    rw [cursor,plus]
    exact keep.filled j hj

#print axioms copy
end Quic.SendVN.RISCV64
