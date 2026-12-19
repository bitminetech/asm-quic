import Proofs.QuicOnLossTimerRISCV64SpaceBack
import Proofs.QuicOnLossTimerWords

noncomputable section
namespace Quic.OnLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {k : Lookup} {x : Address}

def callStep (base : Address) (off : Nat) (dest : Address) (s : RAMMachine) : RAMMachine :=
  put (put (put (stage base off s) .nextPC dest) .x1 (address base (off+4))) .PC dest

theorem one_call (e : Loaded load a) {i : Nat} (h : At (a := a) load s i)
    (site : i ∈ rvSites) (width : instructionWidth i = 4)
    (delta : BitVec 21) (encoding : Quic.HeapFree.RISCV64.expand (expand (instructionAt i)) =
      .JAL (delta, r 1)) (dest : Address)
    (target : (buffers a).entry + BitVec.ofNat 64 i + sign_extend (m := 64) delta = dest)
    (align : dest.toNat % 4 = 0) :
    let t := callStep load.actualEntry i dest s
    Runs a [observe (address load.actualEntry i) i s] s t ∧
      t.regs.get? .PC = some dest ∧ CallFrame a t ∧
      t.regs.get? .x1 = some (address (buffers a).entry (i+4)) := by
  let st := stage load.actualEntry i s
  have f := h.frame.trans (stage_frame a load.actualEntry i s)
  have pc : st.regs.get? .PC = some (address load.actualEntry i) :=
    (read_put_other _ _ _ _ (by decide)).trans h.pc
  have next : st.regs.get? .nextPC = some (address load.actualEntry (i+4)) := by
    unfold st stage
    rw [read_put,address,address,width,BitVec.add_assoc,BitVec.ofNat_add]
  have aligned : Sail.BitVec.access dest 0 = 0#1 := halfword_aligned_of_toNat _ (by omega)
  rw [e.entry] at target
  change address load.actualEntry i + sign_extend (m := 64) delta = dest at target
  have effect := callEffect st _ _ delta pc next (target.symm ▸ aligned) (e.controls _ f).2.1
  rw [target] at effect
  have ran := retire_linked_at e h site dest (after :=
    put (put st .nextPC dest) .x1 (address load.actualEntry (i+4))) (by
      unfold executeLeaf
      rw [encoding]
      exact effect)
    ((read_put_other _ .x1 .nextPC _ (by decide)).trans (read_put _ _ _))
  refine ⟨⟨ran, ((((Quic.HeapAlloc.RISCV64.KeepsRegs.refl s).set _ _).set _ _).set _ _).set _ _⟩,
    read_put _ _ _,((f.next _).update _ _ (by simp [duringCall])).pc _,?_⟩
  rw [e.entry]
  exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem HasWord.callKeep {k i : Nat} {v dest base : Address}
    (h : HasWord s k v) (diff : xreg k ≠ .x1) : HasWord (callStep base i dest s) k v := by
  have p : xreg k ≠ .PC := by unfold xreg; split <;> decide
  have n : xreg k ≠ .nextPC := by unfold xreg; split <;> decide
  unfold HasWord at *
  split at h <;> rename_i test
  · simpa only [if_pos test] using h
  simpa only [if_neg test,callStep,stage,read_put_other _ _ _ _ p,read_put_other _ _ _ _ n,
    read_put_other _ _ _ _ diff] using h



theorem pnInputAddr (b : Buffers) :
    b.pnInput .linuxRV = frameBase b + 128 := by
  rw [Buffers.pnInput,work_eq,← frame_eq _,BitVec.add_assoc]
  rfl

theorem pnOutputAddr (b : Buffers) :
    b.pnOutput .linuxRV = frameBase b + 136 := by
  rw [Buffers.pnOutput,work_eq,← frame_eq _,BitVec.add_assoc]
  rfl


theorem target0 (e : Loaded load a) :
    a.b.entry + 42 + sign_extend (m := 64) (-5402 : BitVec 21) = a.b.child .space := by
  have dst := destination e.link e.located e.incoming.1 0
  have target : (callSite .linuxRV 0).kind = .space := by rfl
  rw [target] at dst
  have offset : (callSite .linuxRV 0).entry - (linkMap .linuxRV).entry =
      42 + (-5402 : Address) := by rfl
  rw [dst,offset]
  rw [BitVec.add_assoc] <;> rfl

theorem resume0 (b : Buffers) :
    b.resume .linuxRV 0 = b.entry + 46 := by rfl

theorem target1 (e : Loaded load a) :
    a.b.entry + 88 + sign_extend (m := 64) (-1176 : BitVec 21) = a.b.child .detect := by
  have dst := destination e.link e.located e.incoming.1 1
  have target : (callSite .linuxRV 1).kind = .detect := by rfl
  rw [target] at dst
  have offset : (callSite .linuxRV 1).entry - (linkMap .linuxRV).entry =
      88 + (-1176 : Address) := by rfl
  rw [dst,offset]
  rw [BitVec.add_assoc] <;> rfl

theorem resume1 (b : Buffers) :
    b.resume .linuxRV 1 = b.entry + 92 := by rfl

theorem target2 (e : Loaded load a) :
    a.b.entry + 106 + sign_extend (m := 64) (-2970 : BitVec 21) = a.b.child .tidy := by
  have dst := destination e.link e.located e.incoming.1 2
  have target : (callSite .linuxRV 2).kind = .tidy := by rfl
  rw [target] at dst
  have offset : (callSite .linuxRV 2).entry - (linkMap .linuxRV).entry =
      106 + (-2970 : Address) := by rfl
  rw [dst,offset]
  rw [BitVec.add_assoc] <;> rfl

theorem resume2 (b : Buffers) :
    b.resume .linuxRV 2 = b.entry + 110 := by rfl

theorem target3 (e : Loaded load a) :
    a.b.entry + 116 + sign_extend (m := 64) (-468 : BitVec 21) = a.b.child .timer := by
  have dst := destination e.link e.located e.incoming.1 3
  have target : (callSite .linuxRV 3).kind = .timer := by rfl
  rw [target] at dst
  have offset : (callSite .linuxRV 3).entry - (linkMap .linuxRV).entry =
      116 + (-468 : Address) := by rfl
  rw [dst,offset]
  rw [BitVec.add_assoc] <;> rfl

theorem resume3 (b : Buffers) :
    b.resume .linuxRV 3 = b.entry + 120 := by rfl

theorem target4 (e : Loaded load a) :
    a.b.entry + 134 + sign_extend (m := 64) (-5494 : BitVec 21) = a.b.child .space := by
  have dst := destination e.link e.located e.incoming.1 4
  have target : (callSite .linuxRV 4).kind = .space := by rfl
  rw [target] at dst
  have offset : (callSite .linuxRV 4).entry - (linkMap .linuxRV).entry =
      134 + (-5494 : Address) := by rfl
  rw [dst,offset]
  rw [BitVec.add_assoc] <;> rfl

theorem resume4 (b : Buffers) :
    b.resume .linuxRV 4 = b.entry + 138 := by rfl

theorem target5 (e : Loaded load a) :
    a.b.entry + 180 + sign_extend (m := 64) (-5140 : BitVec 21) = a.b.child .period := by
  have dst := destination e.link e.located e.incoming.1 5
  have target : (callSite .linuxRV 5).kind = .period := by rfl
  rw [target] at dst
  have offset : (callSite .linuxRV 5).entry - (linkMap .linuxRV).entry =
      180 + (-5140 : Address) := by rfl
  rw [dst,offset]
  rw [BitVec.add_assoc] <;> rfl

theorem resume5 (b : Buffers) :
    b.resume .linuxRV 5 = b.entry + 184 := by rfl

theorem target6 (e : Loaded load a) :
    a.b.entry + 242 + sign_extend (m := 64) (-5602 : BitVec 21) = a.b.child .space := by
  have dst := destination e.link e.located e.incoming.1 6
  have target : (callSite .linuxRV 6).kind = .space := by rfl
  rw [target] at dst
  have offset : (callSite .linuxRV 6).entry - (linkMap .linuxRV).entry =
      242 + (-5602 : Address) := by rfl
  rw [dst,offset]
  rw [BitVec.add_assoc] <;> rfl

theorem resume6 (b : Buffers) :
    b.resume .linuxRV 6 = b.entry + 246 := by rfl

theorem target7 (e : Loaded load a) :
    a.b.entry + 280 + sign_extend (m := 64) (-5640 : BitVec 21) = a.b.child .space := by
  have dst := destination e.link e.located e.incoming.1 7
  have target : (callSite .linuxRV 7).kind = .space := by rfl
  rw [target] at dst
  have offset : (callSite .linuxRV 7).entry - (linkMap .linuxRV).entry =
      280 + (-5640 : Address) := by rfl
  rw [dst,offset]
  rw [BitVec.add_assoc] <;> rfl

theorem resume7 (b : Buffers) :
    b.resume .linuxRV 7 = b.entry + 284 := by rfl

theorem target8 (e : Loaded load a) :
    a.b.entry + 322 + sign_extend (m := 64) (78 : BitVec 21) = a.b.child .unacked := by
  have dst := destination e.link e.located e.incoming.1 8
  have target : (callSite .linuxRV 8).kind = .unacked := by rfl
  rw [target] at dst
  have offset : (callSite .linuxRV 8).entry - (linkMap .linuxRV).entry =
      322 + (78 : Address) := by rfl
  rw [dst,offset]
  rw [BitVec.add_assoc] <;> rfl

theorem resume8 (b : Buffers) :
    b.resume .linuxRV 8 = b.entry + 326 := by rfl

theorem target9 (e : Loaded load a) :
    a.b.entry + 360 + sign_extend (m := 64) (-712 : BitVec 21) = a.b.child .timer := by
  have dst := destination e.link e.located e.incoming.1 9
  have target : (callSite .linuxRV 9).kind = .timer := by rfl
  rw [target] at dst
  have offset : (callSite .linuxRV 9).entry - (linkMap .linuxRV).entry =
      360 + (-712 : Address) := by rfl
  rw [dst,offset]
  rw [BitVec.add_assoc] <;> rfl

theorem resume9 (b : Buffers) :
    b.resume .linuxRV 9 = b.entry + 364 := by rfl

theorem Across.refl (s : RAMMachine) : Across s s := ⟨rfl,rfl,rfl,rfl⟩

theorem Across.trans {u : RAMMachine} (h : Across s t) (g : Across t u) : Across s u :=
  ⟨g.1.trans h.1,g.2.1.trans h.2.1,g.2.2.1.trans h.2.2.1,g.2.2.2.trans h.2.2.2⟩

structure Depart (a : Invocation) (k : Lookup) (x : Address) (s t : RAMMachine) : Prop where
  child : SpaceStart a k x t
  anchor : Anchored a t
  keeps : Across s t

end Quic.OnLossTimer.RISCV64
