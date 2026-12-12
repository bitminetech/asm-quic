import Proofs.QuicHeapFreeARM64Memory

namespace Quic.HeapFree.ARM64

open Arm64 Quic.Baseline Registered
open Quic.HeapAlloc (Bytes Write Heap blockBytes)
open Quic.HeapAlloc.ARM64 (putReg putReg_same putReg_other)
open Quic.Put24.Contract (Load Profile)

theorem one {base : Word} {s t : State} (i : Fin words.length)
    (img : HasImage base s.mem) (live : s.status = .Running)
    (pc : s.pc = pcAt base i.val) (eval : run base i.val s = t) :
    Steps base [observe base i.val s] s t := by
  apply nextAt i img live pc _ (.nil t)
  simpa only [run, List.getElem!_eq_getElem?_getD,
    List.getElem?_eq_getElem (show i.val < instructions.length from i.isLt), Option.getD_some]
    using eval

theorem pc_plus (base : Word) (i j : Nat) :
    pcAt base i + BitVec.ofNat 64 (4 * j) = pcAt base (i + j) := by
  unfold pcAt
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]

theorem pc_next {base : Word} {s : State} {i : Nat}
    (pc : s.pc = pcAt base i) :
    s.advancePC.pc = pcAt base (i + 1) := by
  change s.pc + 4 = _
  rw [pc]
  exact pc_plus base i 1

theorem pc_put {base : Word} {s : State} {i : Nat} (pc : s.pc = pcAt base i)
    (r : BitVec 5) (v : Word) :
    (putReg s r v).advancePC.pc = pcAt base (i + 1) :=
  pc_next pc

theorem no_interaction {os : OS} {load : Load os.profile}
    {a : Invocation} {events : List Event} {t : State}
    (run : (registered os).run load a events t) :
    (registered os).externalActions load events = [] := by
  obtain ⟨steps, ret⟩ := run
  clear ret
  generalize start : a.initial = s at steps
  clear start
  induction steps with
  | nil => rfl
  | @next first _ _ i _ _ _ _ ih =>
    have mem : (observe load.actualEntry i.val first).pc ∈
        (List.range words.length).map (fun j => load.actualEntry + BitVec.ofNat 64 (j * 4)) :=
      List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, by
        unfold observe
        rw [Nat.mul_comm]⟩
    simp only [registered] at ⊢ ih
    rw [List.filterMap_cons, if_pos mem]
    exact ih

theorem reg_advance (s : State) (r : BitVec 5) : reg s.advancePC r = reg s r := rfl
theorem reg_setPC (s : State) (pc : Word) (r : BitVec 5) : reg (s.setPC pc) r = reg s r := rfl
theorem reg_setMem (s : State) (m : Memory) (r : BitVec 5) : reg (s.setMem m) r = reg s r := rfl
theorem reg_setState (s : State) (flags : PState) (r : BitVec 5) :
    reg (s.setPState flags) r = reg s r := rfl

structure Preserved (s t : State) : Prop where
  status : t.status = s.status
  sp : t.sp = s.sp
  vectors : t.vregs = s.vregs
  regs : ∀ r : BitVec 5, 18 ≤ r.toNat → t.regs.read r = s.regs.read r

theorem Preserved.refl (s : State) : Preserved s s := ⟨rfl, rfl, rfl, fun _ _ => rfl⟩

theorem Preserved.trans {s t u : State} (h : Preserved s t) (k : Preserved t u) :
    Preserved s u :=
  ⟨k.status.trans h.status, k.sp.trans h.sp, k.vectors.trans h.vectors,
    fun r hr => (k.regs r hr).trans (h.regs r hr)⟩

theorem Preserved.setPC (s : State) (pc : Word) : Preserved s (s.setPC pc) := ⟨rfl, rfl, rfl, fun _ _ => rfl⟩

theorem Preserved.advance (s : State) : Preserved s s.advancePC := ⟨rfl, rfl, rfl, fun _ _ => rfl⟩

theorem Preserved.flags (s : State) (flags : PState) :
    Preserved s (s.setPState flags) := ⟨rfl, rfl, rfl, fun _ _ => rfl⟩

theorem Preserved.memory (s : State) (m : Memory) :
    Preserved s (s.setMem m) := ⟨rfl, rfl, rfl, fun _ _ => rfl⟩

theorem Preserved.put (s : State) (r : BitVec 5) (v : Word) (scratch : r.toNat < 18) :
    Preserved s (putReg s r v) := by
  have nonSP : r ≠ 31#5 := by
    intro eq
    exact (by decide : ¬ (31#5).toNat < 18) (eq ▸ scratch)
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro q hq
  have neq : q ≠ r := by
    intro eq
    have lower : 18 ≤ r.toNat := eq ▸ hq
    omega
  simp [putReg, State.writeReg64, RegFile.read, RegFile.write, nonSP, neq]

theorem Preserved.returned (os : OS) (load : Load os.profile)
    {a : Invocation} {t : State} (e : LoadedEntry load a) (h : Preserved a.initial t)
    (ret : t.pc = returnPC load) : (registered os).returned load a t :=
  ⟨ret, h.sp, h.status.trans e.live, h.regs, h.vectors⟩

theorem read_event {p : Buffers} (l : Leases p image.length 0)
    (i : Fin words.length) {address : Word} {width : Nat}
    (fit : inside p.stateRegion address width ∨ inside p.offsetRegion address width) :
    permitted p image.length 0 ⟨pcAt p.entry i.val, 4, [(.read, address, width)]⟩ := by
  refine ⟨code_fits l i, ?_⟩
  intro op member
  rw [List.mem_singleton] at member
  subst op
  exact fit.elim Or.inl (Or.inr ∘ Or.inl)

theorem write_event {p : Buffers} (l : Leases p image.length 0)
    (i : Fin words.length) {address : Word} {width : Nat}
    (fit : inside p.stateRegion address width) :
    permitted p image.length 0 ⟨pcAt p.entry i.val, 4, [(.write, address, width)]⟩ := by
  refine ⟨code_fits l i, ?_⟩
  intro op member
  rw [List.mem_singleton] at member
  subst op
  exact fit

theorem plain_event {p : Buffers} (l : Leases p image.length 0) (i : Fin words.length) :
    permitted p image.length 0 ⟨pcAt p.entry i.val, 4, []⟩ :=
  ⟨code_fits l i, by simp⟩

theorem heap_order_word : ∀ top : Fin 64,
    BitVec.ofNat 64 (countLeadingZeros (reverseBits (BitVec.ofNat 64 (blockBytes top.val)))) =
      BitVec.ofNat 64 top.val := by decide +kernel

end Quic.HeapFree.ARM64
