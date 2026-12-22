import Expected.QuicTlsHashRISCV64Native
import Proofs.QuicTlsHashRISCV64Execution

noncomputable section
namespace Quic.TlsHash.RISCV64.Native
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM
open Crypto.RISCV64 Crypto.RISCV64.SailPort

set_option maxHeartbeats 800000
set_option maxRecDepth 12000

variable {q : Scope} {p : Placement} {m : Machine} {s : CPU}


variable {base : Addr} {perm : Rights}
open Quic.RISCV64.WordRAM
open Crypto.Reference (ByteList)

abbrev start (p : Placement) (base : Addr) (m : Machine) := entered (profile := .current) p m base

theorem initialized_put (h : Initialized m) (r : Register) (v : RegisterType r) :
    Initialized (put m r v) := by
  intro t a b c
  by_cases same : t = r
  · subst t
    exact ⟨_,read_put _ _ _⟩
  · rw [read_put_other _ _ _ _ same]
    exact h t a b c

theorem ready (e : Entry p base m perm) : Initialized (start p base m) := by
  have save (n : Nat) : Initialized (pushState p m base n) := by
    induction n with
    | zero => exact initialized_put (initialized_put (initialized_put e.initialized _ _) _ _) _ _
    | succ n ih =>
      apply initialized_put
      intro r a b c
      rw [word_regs]
      exact initialized_put ih _ _ r a b c
  unfold start entered prepared withOutput
  iterate 10 apply initialized_put
  exact save 13

theorem initialized_gpr (h : Initialized m) (r : Crypto.RISCV64.Reg) :
    ∃ v, readGpr m r = some v := by
  have all (n : Nat) (hn : n < 32) : ∃ v, readGpr m (BitVec.ofNat 5 n) = some v := by
    bounded_cases n
    · exact ⟨0,rfl⟩
    · obtain ⟨v,hv⟩ := h .x1 (by decide) (by decide) (by decide)
      exact ⟨v,congrArg (Option.map (fun x : Addr => x)) hv⟩
    · obtain ⟨v,hv⟩ := h .x2 (by decide) (by decide) (by decide)
      exact ⟨v,congrArg (Option.map (fun x : Addr => x)) hv⟩
    · obtain ⟨v,hv⟩ := h .x3 (by decide) (by decide) (by decide)
      exact ⟨v,congrArg (Option.map (fun x : Addr => x)) hv⟩
    · obtain ⟨v,hv⟩ := h .x4 (by decide) (by decide) (by decide)
      exact ⟨v,congrArg (Option.map (fun x : Addr => x)) hv⟩
    · obtain ⟨v,hv⟩ := h .x5 (by decide) (by decide) (by decide)
      exact ⟨v,congrArg (Option.map (fun x : Addr => x)) hv⟩
    · obtain ⟨v,hv⟩ := h .x6 (by decide) (by decide) (by decide)
      exact ⟨v,congrArg (Option.map (fun x : Addr => x)) hv⟩
    · obtain ⟨v,hv⟩ := h .x7 (by decide) (by decide) (by decide)
      exact ⟨v,congrArg (Option.map (fun x : Addr => x)) hv⟩
    · obtain ⟨v,hv⟩ := h .x8 (by decide) (by decide) (by decide)
      exact ⟨v,congrArg (Option.map (fun x : Addr => x)) hv⟩
    · obtain ⟨v,hv⟩ := h .x9 (by decide) (by decide) (by decide)
      exact ⟨v,congrArg (Option.map (fun x : Addr => x)) hv⟩
    · obtain ⟨v,hv⟩ := h .x10 (by decide) (by decide) (by decide)
      exact ⟨v,congrArg (Option.map (fun x : Addr => x)) hv⟩
    · obtain ⟨v,hv⟩ := h .x11 (by decide) (by decide) (by decide)
      exact ⟨v,congrArg (Option.map (fun x : Addr => x)) hv⟩
    · obtain ⟨v,hv⟩ := h .x12 (by decide) (by decide) (by decide)
      exact ⟨v,congrArg (Option.map (fun x : Addr => x)) hv⟩
    · obtain ⟨v,hv⟩ := h .x13 (by decide) (by decide) (by decide)
      exact ⟨v,congrArg (Option.map (fun x : Addr => x)) hv⟩
    · obtain ⟨v,hv⟩ := h .x14 (by decide) (by decide) (by decide)
      exact ⟨v,congrArg (Option.map (fun x : Addr => x)) hv⟩
    · obtain ⟨v,hv⟩ := h .x15 (by decide) (by decide) (by decide)
      exact ⟨v,congrArg (Option.map (fun x : Addr => x)) hv⟩
    · obtain ⟨v,hv⟩ := h .x16 (by decide) (by decide) (by decide)
      exact ⟨v,congrArg (Option.map (fun x : Addr => x)) hv⟩
    · obtain ⟨v,hv⟩ := h .x17 (by decide) (by decide) (by decide)
      exact ⟨v,congrArg (Option.map (fun x : Addr => x)) hv⟩
    · obtain ⟨v,hv⟩ := h .x18 (by decide) (by decide) (by decide)
      exact ⟨v,congrArg (Option.map (fun x : Addr => x)) hv⟩
    · obtain ⟨v,hv⟩ := h .x19 (by decide) (by decide) (by decide)
      exact ⟨v,congrArg (Option.map (fun x : Addr => x)) hv⟩
    · obtain ⟨v,hv⟩ := h .x20 (by decide) (by decide) (by decide)
      exact ⟨v,congrArg (Option.map (fun x : Addr => x)) hv⟩
    · obtain ⟨v,hv⟩ := h .x21 (by decide) (by decide) (by decide)
      exact ⟨v,congrArg (Option.map (fun x : Addr => x)) hv⟩
    · obtain ⟨v,hv⟩ := h .x22 (by decide) (by decide) (by decide)
      exact ⟨v,congrArg (Option.map (fun x : Addr => x)) hv⟩
    · obtain ⟨v,hv⟩ := h .x23 (by decide) (by decide) (by decide)
      exact ⟨v,congrArg (Option.map (fun x : Addr => x)) hv⟩
    · obtain ⟨v,hv⟩ := h .x24 (by decide) (by decide) (by decide)
      exact ⟨v,congrArg (Option.map (fun x : Addr => x)) hv⟩
    · obtain ⟨v,hv⟩ := h .x25 (by decide) (by decide) (by decide)
      exact ⟨v,congrArg (Option.map (fun x : Addr => x)) hv⟩
    · obtain ⟨v,hv⟩ := h .x26 (by decide) (by decide) (by decide)
      exact ⟨v,congrArg (Option.map (fun x : Addr => x)) hv⟩
    · obtain ⟨v,hv⟩ := h .x27 (by decide) (by decide) (by decide)
      exact ⟨v,congrArg (Option.map (fun x : Addr => x)) hv⟩
    · obtain ⟨v,hv⟩ := h .x28 (by decide) (by decide) (by decide)
      exact ⟨v,congrArg (Option.map (fun x : Addr => x)) hv⟩
    · obtain ⟨v,hv⟩ := h .x29 (by decide) (by decide) (by decide)
      exact ⟨v,congrArg (Option.map (fun x : Addr => x)) hv⟩
    · obtain ⟨v,hv⟩ := h .x30 (by decide) (by decide) (by decide)
      exact ⟨v,congrArg (Option.map (fun x : Addr => x)) hv⟩
    · obtain ⟨v,hv⟩ := h .x31 (by decide) (by decide) (by decide)
      exact ⟨v,congrArg (Option.map (fun x : Addr => x)) hv⟩
  simpa using all r.toNat r.isLt

def cpu (p : Placement) (base : Addr) (m : Machine) (perm : Rights) : CPU :=
  ⟨target .current base, Vector.ofFn fun i => (readGpr (start p base m) (BitVec.ofNat 5 i.val)).getD 0,
    Arm64.Memory.ofFn (view p (start p base m)).byteAt perm⟩

theorem matched (e : Entry p base m perm) :
    Match (scope p base m) (start p base m) (cpu p base m perm) := by
  have f := prefix_allowed (entered_frame e.toEntryConditions)
  refine ⟨⟨read_put _ _ _,?_⟩,fun _ => rfl,⟨⟨⟨?_,f.1.tags,f.1.effects,f.1.cycles,f.1.nondeterminism⟩,f.1.retains⟩,f.2⟩⟩
  · intro r
    obtain ⟨v,hv⟩ := initialized_gpr (ready e) r
    by_cases zero : r = 0
    · subst r
      rfl
    rw [CPU.reg,if_neg zero]
    simp [cpu,hv]
  · intro r hr
    apply f.1.registers
    cases r <;> first | rfl | exact False.elim ((by decide : ¬ IsSystemRegister _) hr)

theorem reg1 (h : Match (scope p base m) (start p base m) s) : s.reg 1 = base + 40 := by
  apply Option.some.inj
  rw [← h.regs.gprs]
  exact congrArg (Option.map (fun x : Addr => x)) (entered_link (profile := .current) p m base)

theorem reg2 (h : Match (scope p base m) (start p base m) s) : s.reg 2 = frameBase m := by
  apply Option.some.inj
  rw [← h.regs.gprs]
  exact congrArg (Option.map (fun x : Addr => x)) (entered_sp (profile := .current) p m base)

theorem reg10 (h : Match (scope p base m) (start p base m) s) : s.reg 10 = tlsPointer m + 704 := by
  apply Option.some.inj
  rw [← h.regs.gprs]
  exact congrArg (Option.map (fun x : Addr => x)) (entered_input (profile := .current) p m base)

theorem reg11 (h : Match (scope p base m) (start p base m) s) : s.reg 11 = tlsPointer m + 616 := by
  apply Option.some.inj
  rw [← h.regs.gprs]
  exact congrArg (Option.map (fun x : Addr => x)) (entered_output (profile := .current) p m base)

end Quic.TlsHash.RISCV64.Native
