import Proofs.QuicDeriveSecretRISCV64Push

noncomputable section
namespace Quic.DeriveSecret.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.DeriveSecret.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

theorem At.move {off src : Nat} {v : Address} (h : At p base s t off)
    (e : Entry p base s perm) (read : HasWord t src v) (known : ValidReg src)
    (dst : Nat) (write : ValidReg dst) (site : Certified off 2 (.RTYPE (rx src,rx 0,rx dst,.ADD))) :
    let u := set t (offset base (off+2)) dst v
    Path base t [observe (offset base off) off t] u ∧ At p base s u (off+2) := by
  have path := h.addReg e (zero t) read (.inl rfl) (.inr known) dst write site
  rw [show (0 : Address) + v = v from BitVec.zero_add _] at path
  exact path

theorem calledWord {k : Nat} {v : Address} (h : HasWord t k v) (diff : xreg k ≠ .x1) :
    HasWord (called base t) k v := by
  simpa only [HasWord,called,stage,read_put_other _ _ _ _ (noPC k),
    read_put_other _ _ _ _ diff,read_put_other _ _ _ _ (noNext k)] using h

structure Entered (p : Placement) (base : Address) (s t : RAMMachine) : Prop where
  pc : t.regs.get? .PC = some (hashPC base)
  ra : t.regs.get? .x1 = some (offset base 42)
  arg : t.regs.get? .x10 = some (tls s)
  bp : t.regs.get? .x18 = some (tls s)
  sp : t.regs.get? .x2 = some (stack s)
  init : Native.Initialized t
  frame : Frame s t (outer p s)
  slots : Slots p s t 13
  secret : HasWord t 19 (pointers s).secret
  label : HasWord t 20 (pointers s).label
  length : HasWord t 21 (pointers s).length
  dst : HasWord t 22 (pointers s).dst

def prefixLog (base sp : Address) :=
  ([quiet base 0] ++ (List.range 13).map (spillEvent base sp)) ++ [quiet base 28,quiet base 30,quiet base 32,quiet base 34,quiet base 36,quiet base 38]

theorem enter (e : Entry p base s perm) :
    ∃ t, Path base s (prefixLog base (stack s)) t ∧ Entered p base s t := by
  obtain ⟨t,path,h⟩ := pushAll e (Nat.le_refl 13)
  have bp : HasWord t 18 (tls s) := h.regs 3 (by decide)
  let t1 := set t (offset base 30) 19 ((pointers s).secret)
  have v0 : HasWord t 10 ((pointers s).secret) := by
    exact h.secret
  obtain ⟨p1,a1⟩ := h.pos.move e v0 (valid 10 (by decide)) 19 (valid 19 (by decide)) site28
  let t2 := set t1 (offset base 32) 20 ((pointers s).label)
  have v1 : HasWord t1 11 ((pointers s).label) := by
    refine HasWord.keep ?_ (by decide)
    exact h.label
  obtain ⟨p2,a2⟩ := a1.move e v1 (valid 11 (by decide)) 20 (valid 20 (by decide)) site30
  let t3 := set t2 (offset base 34) 21 ((pointers s).length)
  have v2 : HasWord t2 12 ((pointers s).length) := by
    refine HasWord.keep ?_ (by decide)
    refine HasWord.keep ?_ (by decide)
    exact h.length
  obtain ⟨p3,a3⟩ := a2.move e v2 (valid 12 (by decide)) 21 (valid 21 (by decide)) site32
  let t4 := set t3 (offset base 36) 22 ((pointers s).dst)
  have v3 : HasWord t3 13 ((pointers s).dst) := by
    refine HasWord.keep ?_ (by decide)
    refine HasWord.keep ?_ (by decide)
    refine HasWord.keep ?_ (by decide)
    exact h.dst
  obtain ⟨p4,a4⟩ := a3.move e v3 (valid 13 (by decide)) 22 (valid 22 (by decide)) site34
  let t5 := set t4 (offset base 38) 10 (tls s)
  have v4 : HasWord t4 18 (tls s) := by
    refine HasWord.keep ?_ (by decide)
    refine HasWord.keep ?_ (by decide)
    refine HasWord.keep ?_ (by decide)
    refine HasWord.keep ?_ (by decide)
    exact bp
  obtain ⟨p5,a5⟩ := a4.move e v4 (valid 18 (by decide)) 10 (valid 10 (by decide)) site36
  have call := a5.call e
  refine ⟨called base t5,path.trans (p1.trans (p2.trans (p3.trans (p4.trans (p5.trans call))))),
    read_put _ _ _,(read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _),?_,?_,?_,?_,?_,h.slots,?_,?_,?_,?_⟩
  · exact calledWord (k:=10) (t:=t5) (wrote _ _ _ _ (by decide)) (by decide)
  · exact calledWord (k:=18) (t:=t5) (v4.keep (by decide)) (by decide)
  · change HasWord (called base t5) 2 (stack s)
    refine calledWord ?_ (by decide)
    iterate 5 refine HasWord.keep ?_ (by decide)
    exact h.sp
  · unfold called t5 t4 t3 t2 t1 set stage
    repeat apply Native.initialized_put
    exact h.init
  · unfold called t5 t4 t3 t2 t1 set stage
    repeat (refine frame_put ?_ _ _ ?_; all_goals try rfl)
    exact h.frame
  · refine calledWord ?_ (by decide)
    iterate 4 refine HasWord.keep ?_ (by decide)
    exact wrote _ _ _ _ (by decide)
  · refine calledWord ?_ (by decide)
    iterate 3 refine HasWord.keep ?_ (by decide)
    exact wrote _ _ _ _ (by decide)
  · refine calledWord ?_ (by decide)
    iterate 2 refine HasWord.keep ?_ (by decide)
    exact wrote _ _ _ _ (by decide)
  · refine calledWord ?_ (by decide)
    iterate 1 refine HasWord.keep ?_ (by decide)
    exact wrote _ _ _ _ (by decide)

end Quic.DeriveSecret.RISCV64
