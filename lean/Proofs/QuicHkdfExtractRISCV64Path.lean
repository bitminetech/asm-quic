import Proofs.QuicHkdfExtractRISCV64Local
import Proofs.QuicHkdfExtractRISCV64Hash
import Proofs.AsmCrypto.HKDFSHA256.RISCV64ExtractCall

noncomputable section
namespace Quic.HkdfExtract.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.TlsHash.RISCV64.Native
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.HMACSHA256 (Routine)
local notation "Hop" => Crypto.HMACSHA256.RISCV64.Op

set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

variable {q : Scope} {m : Machine} {s : CPU}

open Crypto.HMACSHA256.RISCV64 (ProgramExecution ProgramStep shaAddress)
open Crypto.ARM64.Imported (read8_of_cell)

variable {base : Addr} {t : CPU} {event : List Access} {trace : List (List Access)}

structure Loaded (q : Scope) (base : Addr) (s : CPU) : Prop where
  code : q.code = shaAddress base
  sha : ImageLoaded q.code s.mem
  readOnly : ImageReadOnly q.code s.mem
  reads : ∀ p, (s.mem.perm p).r = true → q.read p
  writes : ∀ p, ((s.mem.perm p).w && !(s.mem.perm p).x) = true → q.write p

theorem Loaded.grants (h : Loaded q base s) (a : Access) (ok : a.permitted s.mem = true) :
    GrantAt q a := by
  cases a with
  | fetch => trivial
  | read p w =>
    intro j hj
    simp only [Access.permitted, Arm64.Memory.canRead, Bool.and_eq_true] at ok
    exact h.reads _ ((Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp ok.2.1 j hj)
  | write p w =>
    intro j hj
    simp only [Access.permitted, Arm64.Memory.canWrite, Bool.and_eq_true] at ok
    exact h.writes _ ((Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp ok.2 j hj)

theorem Loaded.next (h : Loaded q base s) (step : ProgramStep base s event t) :
    Loaded q base t := by
  refine ⟨h.code, ?_, ?_, ?_, ?_⟩
  · intro i hi
    exact (read8_of_cell _ (step.protected _ (h.readOnly i hi))).trans (h.sha i hi)
  · intro i hi
    simp only [step.perm]
    exact h.readOnly i hi
  · intro p
    rw [step.perm]
    exact h.reads p
  · intro p
    rw [step.perm]
    exact h.writes p

theorem retireCrypto (P : Platform q) (F : LocalFetch q base) (v : Match q m s)
    (h : Loaded q base s) (step : ProgramStep base s event t) :
    ∃ out, Observation m out event ∧ Match q out t ∧ Frame q m out := by
  have grants := fun a ha => h.grants a (List.all_eq_true.mp step.allowed a ha)
  cases step with
  | hmac member linked allowed => exact localStep P F v member linked grants allowed
  | @sha _ _ _ ret checked =>
    rw [← h.code] at checked
    cases decoded : fetched q.code s with
    | none => simp [checkedStep,decoded] at checked
    | some i =>
      by_cases perms : (i.observations s).all (Access.permitted s.mem) = true
      · simp only [checkedStep, decoded, perms, if_true, Option.some.injEq, Prod.mk.injEq] at checked
        obtain ⟨rfl,rfl,_⟩ := checked
        have legacy := (fetch_loaded q.code s h.sha).symm.trans decoded
        obtain ⟨out,inst,regs,frame⟩ := shaStep P v h.sha legacy grants perms
        exact ⟨out,.sha inst,regs,frame⟩
      · simp [checkedStep,decoded,perms] at checked

/-- Realize every event group in a linked execution by one Sail step.
The RAM and permission invariants survive both kinds of instruction. -/
theorem path (P : Platform q) (F : LocalFetch q base)
    (v : Match q m s) (h : Loaded q base s) (execution : ProgramExecution base s trace t) :
    ∃ out, Run m trace out ∧ Match q out t ∧ Frame q m out ∧
      ∀ e ∈ trace, ∀ a ∈ e, GrantAt q a := by
  induction execution generalizing m with
  | nil =>
    exact ⟨m,.nil _,v,⟨⟨⟨fun _ _ => rfl,rfl,rfl,rfl,rfl⟩,fun _ i => i⟩,fun _ _ => rfl⟩,by simp⟩
  | cons step _ ih =>
    obtain ⟨next,head,view,same⟩ := retireCrypto P F v h step
    obtain ⟨out,run,result,frame,rights⟩ := ih view (h.next step)
    refine ⟨out,.cons head run,result,same.trans frame,?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | tail
    · exact fun a ha => h.grants a (List.all_eq_true.mp step.allowed a ha)
    · exact rights e tail

end Quic.HkdfExtract.RISCV64
