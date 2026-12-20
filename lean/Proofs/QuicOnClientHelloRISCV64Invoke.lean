import Proofs.QuicOnClientHelloRISCV64WordSites

noncomputable section
namespace Quic.OnClientHello.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.OnClientHello.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

def callOffset (k : Field) := wordOffset k + 26

def decoderSite (k : Field) : Site .linuxRV :=
  ⟨match k with | .legacy => 0 | .suites => 2 | .suite => 3 | .block => 6 | .tag => 7 | .length => 8 | .version => 10 | .groups => 11 | .group => 12 | .shares => 13 | .shareGroup => 14 | .shareLength => 15, by cases k <;> decide⟩

def distance : Field → BitVec 21
  | .legacy => -10812
  | .suites => -10936
  | .suite => -11006
  | .block => -11170
  | .tag => -11242
  | .length => -11300
  | .version => -11468
  | .groups => -11538
  | .group => -11606
  | .shares => -11684
  | .shareGroup => -11752
  | .shareLength => -11812

theorem decoderPresent : used .linuxRV .rd16 := by
  unfold used
  decide +kernel

theorem branchTarget (e : Loaded l a) (k : Field) :
    a.b.entry + BitVec.ofNat 64 (callOffset k) + sign_extend (m := 64) (distance k) =
      a.b.child .rd16 := by
  have delta : (callSite (decoderSite k)).entry - (linkMap .linuxRV).entry =
      BitVec.ofNat 64 (callOffset k) + sign_extend (m := 64) (distance k) := by cases k <;> rfl
  have child := e.located.child (decoderSite k)
  rw [show (callSite (decoderSite k)).kind = .rd16 by cases k <;> rfl] at child
  rw [child,(a.calls (decoderSite k)).entryIdentity,(e.link _).1,(e.link _).2.2,
    e.located.entry,l.entryIdentity,e.incoming.1]
  have slide (x y shift off : Address) (eq : y - x = off) :
      x + shift + off = y + shift := by
    rw [← eq,BitVec.add_assoc,BitVec.add_comm shift,← BitVec.add_assoc,
      BitVec.add_comm x,BitVec.sub_add_cancel]
  rw [BitVec.add_assoc]
  exact slide _ _ _ _ delta

def resume (k : Field) (b : Buffers) := b.entry + BitVec.ofNat 64 (callOffset k + 4)

theorem resumeAddress (e : Loaded l a) (k : Field) :
    continuation (a.calls (decoderSite k)) = resume k a.b := by
  have off : (callSite (decoderSite k)).edge.site + BitVec.ofNat 64 (.linuxRV : Profile).callLength =
      (linkMap .linuxRV).entry + BitVec.ofNat 64 (callOffset k + 4) := by cases k <;> rfl
  have swap (x s d : Address) : x+s+d = x+d+s := by
    rw [BitVec.add_assoc,BitVec.add_comm s,← BitVec.add_assoc]
  rw [continuation,(a.calls (decoderSite k)).callIdentity,(e.link _).2.1,(e.link _).2.2,
    resume,e.located.entry,l.entryIdentity,e.incoming.1,swap,off,swap]

variable {load : Load .linuxRV}

def callStep (base : Address) (off : Nat) (dest : Address) (s : RAMMachine) : RAMMachine :=
  put (put (put (stage base off s) .nextPC dest) .x1 (address base (off+4))) .PC dest

theorem one_call (e : Loaded load a) {i : Nat} (h : At (a := a) load s i)
    (site : i ∈ rvSites) (width : instructionWidth i = 4)
    {op : instruction} (dec : (decodeAt i).run s = .ok op s)
    (delta : BitVec 21) (encoding : Quic.HeapFree.RISCV64.expand (expand op) =
      .JAL (delta, r 1)) (dest : Address)
    (target : (buffers a).entry + BitVec.ofNat 64 i + sign_extend (m := 64) delta = dest)
    (align : dest.toNat % 4 = 0) :
    let t := callStep load.actualEntry i dest s
    Runs a [observe (address load.actualEntry i) i s] s t ∧
      t.regs.get? .PC = some dest ∧ CallFrame a t ∧
      t.regs.get? .x1 = some (address (buffers a).entry (i+4)) := by
  let st := stage load.actualEntry i s
  have f := h.frame.next (address load.actualEntry i + BitVec.ofNat 64 (instructionWidth i))
  have pc : st.regs.get? .PC = some (address load.actualEntry i) :=
    (read_put_other _ _ _ _ (by decide)).trans h.pc
  have next : st.regs.get? .nextPC = some (address load.actualEntry (i+4)) := by
    unfold st stage
    rw [read_put,address,address,width,BitVec.add_assoc,BitVec.ofNat_add]
  have aligned : Sail.BitVec.access dest 0 = 0#1 := halfword_aligned_of_toNat _ (by omega)
  rw [show (buffers a).entry = load.actualEntry from e.located.entry] at target
  change address load.actualEntry i + sign_extend (m := 64) delta = dest at target
  have effect := callEffect st _ _ delta pc next (target.symm ▸ aligned) (e.controls _ f).2.1
  rw [target] at effect
  have ran := retire_linked_at e h site dec dest (after :=
    put (put st .nextPC dest) .x1 (address load.actualEntry (i+4))) (by
      unfold executeLeaf
      rw [encoding]
      exact effect)
    ((read_put_other _ .x1 .nextPC _ (by decide)).trans (read_put _ _ _))
  refine ⟨⟨ran, ((((Quic.HeapAlloc.RISCV64.KeepsRegs.refl s).set _ _).set _ _).set _ _).set _ _⟩,
    read_put _ _ _,((f.next _).update _ _ (by simp [duringCall])).pc _,?_⟩
  rw [show (buffers a).entry = load.actualEntry from e.located.entry]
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

private theorem decoderReg (word : BitVec 5) (s : RAMMachine) :
    (encdec_reg_backwards word).run s = .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

theorem decoderOp (k : Field) (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt (callOffset k)).run s = .ok (.JAL (distance k,r 1)) s := by
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled, hartSupports, run_pure]
  cases k
  · change (encdec_backwards 0xdc4fd0ef).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) only [pause,↓run_bind,↓run_pure,decoderReg,enabled,↓reduceIte]
    all_goals rfl
  · change (encdec_backwards 0xd48fd0ef).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) only [pause,↓run_bind,↓run_pure,decoderReg,enabled,↓reduceIte]
    all_goals rfl
  · change (encdec_backwards 0xd02fd0ef).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) only [pause,↓run_bind,↓run_pure,decoderReg,enabled,↓reduceIte]
    all_goals rfl
  · change (encdec_backwards 0xc5efd0ef).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) only [pause,↓run_bind,↓run_pure,decoderReg,enabled,↓reduceIte]
    all_goals rfl
  · change (encdec_backwards 0xc16fd0ef).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) only [pause,↓run_bind,↓run_pure,decoderReg,enabled,↓reduceIte]
    all_goals rfl
  · change (encdec_backwards 0xbdcfd0ef).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) only [pause,↓run_bind,↓run_pure,decoderReg,enabled,↓reduceIte]
    all_goals rfl
  · change (encdec_backwards 0xb34fd0ef).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) only [pause,↓run_bind,↓run_pure,decoderReg,enabled,↓reduceIte]
    all_goals rfl
  · change (encdec_backwards 0xaeefd0ef).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) only [pause,↓run_bind,↓run_pure,decoderReg,enabled,↓reduceIte]
    all_goals rfl
  · change (encdec_backwards 0xaaafd0ef).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) only [pause,↓run_bind,↓run_pure,decoderReg,enabled,↓reduceIte]
    all_goals rfl
  · change (encdec_backwards 0xa5cfd0ef).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) only [pause,↓run_bind,↓run_pure,decoderReg,enabled,↓reduceIte]
    all_goals rfl
  · change (encdec_backwards 0xa18fd0ef).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) only [pause,↓run_bind,↓run_pure,decoderReg,enabled,↓reduceIte]
    all_goals rfl
  · change (encdec_backwards 0x9dcfd0ef).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) only [pause,↓run_bind,↓run_pure,decoderReg,enabled,↓reduceIte]
    all_goals rfl

def callDecoder (k : Field) (a : Invocation) (s : RAMMachine) :=
  callStep a.b.entry (callOffset k) (a.b.child .rd16) s

theorem decoderStep (k : Field) (e : Loaded l a) (pc : At (a := a) l s (callOffset k)) :
    let t := callDecoder k a s
    Runs a [observe (address a.b.entry (callOffset k)) (callOffset k) s] s t ∧
      t.regs.get? .PC = some (a.b.child .rd16) ∧ CallFrame a t ∧
      t.regs.get? .x1 = some (resume k a.b) := by
  have child := e.located.child (decoderSite k)
  rw [show (callSite (decoderSite k)).kind = .rd16 by cases k <;> rfl] at child
  have aligned : (a.b.child .rd16).toNat % 4 = 0 := by
    rw [child,(a.calls _).entryIdentity,(e.link _).1,(e.link _).2.2,l.elfFixed (by simp)]
    cases k <;> decide +kernel
  have ran := one_call e pc (by cases k <;> decide +kernel) (by cases k <;> rfl)
    (decoderOp k s (e.controls _ pc.frame).2.2) (distance k) rfl _ (branchTarget e k) aligned
  rw [← e.located.entry] at ran
  exact ran

end Quic.OnClientHello.RISCV64
