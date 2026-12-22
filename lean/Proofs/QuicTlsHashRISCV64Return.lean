import Proofs.QuicTlsHashRISCV64Caller

noncomputable section
namespace Quic.TlsHash.RISCV64.Native
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

open Quic.RISCV64.LinuxRAM
open Crypto.RISCV64 Crypto.RISCV64.SailPort

set_option maxHeartbeats 800000
set_option maxRecDepth 12000

variable {q : Scope} {p : Placement} {m : Machine} {s : CPU}


variable {base : Addr} {perm : Rights} {out : CPU} {t : Machine}
attribute [local irreducible] Crypto.RISCV64.image

theorem grants (h : Match (scope p base m) (start p base m) s)
    (entry : CallerEntry (target .current base) s (message p m) 7464)
    (execution : ImageExecution (target .current base) s (callCode (message p m).bytes.size) out) :
    ∀ a ∈ accessTrace (callCode (message p m).bytes.size) s, GrantAt (scope p base m) a := by
  intro a ha
  have safe := borrowed_access_safe entry execution a ha
  cases a with
  | fetch => trivial
  | read a w =>
    intro i hi
    have hit := safe.1 _ ⟨i,hi,rfl⟩
    simp only [Crypto.Baseline.BorrowScope.protected,callBorrow,callerInput,callerOutput,callerStack,
      reg10 h,reg11 h,stack h] at hit
    exact hit
  | write a w =>
    intro i hi
    have hit := safe.2.1 _ ⟨i,hi,rfl⟩
    simp only [callBorrow,callerOutput,callerStack,reg11 h,stack h] at hit
    exact hit

theorem x1 (h : RegistersAgree m s) : m.regs.get? .x1 = some (s.reg 1) := by
  have g : Option.map (id : Addr → Addr) (m.regs.get? .x1) = some (s.reg 1) := h.gprs 1
  simpa only [Option.map_id] using g

theorem x2 (h : RegistersAgree m s) : m.regs.get? .x2 = some (s.reg 2) := by
  have g : Option.map (id : Addr → Addr) (m.regs.get? .x2) = some (s.reg 2) := h.gprs 2
  simpa only [Option.map_id] using g

theorem x3 (h : RegistersAgree m s) : m.regs.get? .x3 = some (s.reg 3) := by
  have g : Option.map (id : Addr → Addr) (m.regs.get? .x3) = some (s.reg 3) := h.gprs 3
  simpa only [Option.map_id] using g

theorem x4 (h : RegistersAgree m s) : m.regs.get? .x4 = some (s.reg 4) := by
  have g : Option.map (id : Addr → Addr) (m.regs.get? .x4) = some (s.reg 4) := h.gprs 4
  simpa only [Option.map_id] using g

theorem x8 (h : RegistersAgree m s) : m.regs.get? .x8 = some (s.reg 8) := by
  have g : Option.map (id : Addr → Addr) (m.regs.get? .x8) = some (s.reg 8) := h.gprs 8
  simpa only [Option.map_id] using g

theorem x9 (h : RegistersAgree m s) : m.regs.get? .x9 = some (s.reg 9) := by
  have g : Option.map (id : Addr → Addr) (m.regs.get? .x9) = some (s.reg 9) := h.gprs 9
  simpa only [Option.map_id] using g

theorem x10 (h : RegistersAgree m s) : m.regs.get? .x10 = some (s.reg 10) := by
  have g : Option.map (id : Addr → Addr) (m.regs.get? .x10) = some (s.reg 10) := h.gprs 10
  simpa only [Option.map_id] using g

theorem x18 (h : RegistersAgree m s) : m.regs.get? .x18 = some (s.reg 18) := by
  have g : Option.map (id : Addr → Addr) (m.regs.get? .x18) = some (s.reg 18) := h.gprs 18
  simpa only [Option.map_id] using g

theorem x19 (h : RegistersAgree m s) : m.regs.get? .x19 = some (s.reg 19) := by
  have g : Option.map (id : Addr → Addr) (m.regs.get? .x19) = some (s.reg 19) := h.gprs 19
  simpa only [Option.map_id] using g

theorem x20 (h : RegistersAgree m s) : m.regs.get? .x20 = some (s.reg 20) := by
  have g : Option.map (id : Addr → Addr) (m.regs.get? .x20) = some (s.reg 20) := h.gprs 20
  simpa only [Option.map_id] using g

theorem x21 (h : RegistersAgree m s) : m.regs.get? .x21 = some (s.reg 21) := by
  have g : Option.map (id : Addr → Addr) (m.regs.get? .x21) = some (s.reg 21) := h.gprs 21
  simpa only [Option.map_id] using g

theorem x22 (h : RegistersAgree m s) : m.regs.get? .x22 = some (s.reg 22) := by
  have g : Option.map (id : Addr → Addr) (m.regs.get? .x22) = some (s.reg 22) := h.gprs 22
  simpa only [Option.map_id] using g

theorem x23 (h : RegistersAgree m s) : m.regs.get? .x23 = some (s.reg 23) := by
  have g : Option.map (id : Addr → Addr) (m.regs.get? .x23) = some (s.reg 23) := h.gprs 23
  simpa only [Option.map_id] using g

theorem x24 (h : RegistersAgree m s) : m.regs.get? .x24 = some (s.reg 24) := by
  have g : Option.map (id : Addr → Addr) (m.regs.get? .x24) = some (s.reg 24) := h.gprs 24
  simpa only [Option.map_id] using g

theorem x25 (h : RegistersAgree m s) : m.regs.get? .x25 = some (s.reg 25) := by
  have g : Option.map (id : Addr → Addr) (m.regs.get? .x25) = some (s.reg 25) := h.gprs 25
  simpa only [Option.map_id] using g

theorem x26 (h : RegistersAgree m s) : m.regs.get? .x26 = some (s.reg 26) := by
  have g : Option.map (id : Addr → Addr) (m.regs.get? .x26) = some (s.reg 26) := h.gprs 26
  simpa only [Option.map_id] using g

theorem x27 (h : RegistersAgree m s) : m.regs.get? .x27 = some (s.reg 27) := by
  have g : Option.map (id : Addr → Addr) (m.regs.get? .x27) = some (s.reg 27) := h.gprs 27
  simpa only [Option.map_id] using g

theorem saved (before : RegistersAgree m s) (after : RegistersAgree t out)
    {msg : Crypto.Reference.ByteList} (r : CallResult s out msg) :
    ∀ i, 0 < i → i < 13 → savedGpr t i = savedGpr m i := by
  intro i lo hi
  bounded_cases i
  · omega
  · rw [savedGpr,savedGpr,x8 after,x8 before]
    exact congrArg some (show out.reg 8 = s.reg 8 from congrArg (fun v : Vector Addr 8 => v[0]) r.restored)
  · rw [savedGpr,savedGpr,x9 after,x9 before]
    exact congrArg some (show out.reg 9 = s.reg 9 from congrArg (fun v : Vector Addr 8 => v[1]) r.restored)
  · rw [savedGpr,savedGpr,x18 after,x18 before]
    exact congrArg some (show out.reg 18 = s.reg 18 from congrArg (fun v : Vector Addr 8 => v[2]) r.restored)
  · rw [savedGpr,savedGpr,x19 after,x19 before]
    exact congrArg some (show out.reg 19 = s.reg 19 from congrArg (fun v : Vector Addr 8 => v[3]) r.restored)
  · rw [savedGpr,savedGpr,x20 after,x20 before]
    exact congrArg some (show out.reg 20 = s.reg 20 from congrArg (fun v : Vector Addr 8 => v[4]) r.restored)
  · rw [savedGpr,savedGpr,x21 after,x21 before]
    exact congrArg some (show out.reg 21 = s.reg 21 from congrArg (fun v : Vector Addr 8 => v[5]) r.restored)
  · rw [savedGpr,savedGpr,x22 after,x22 before]
    exact congrArg some (show out.reg 22 = s.reg 22 from congrArg (fun v : Vector Addr 8 => v[6]) r.restored)
  · rw [savedGpr,savedGpr,x23 after,x23 before]
    exact congrArg some (show out.reg 23 = s.reg 23 from congrArg (fun v : Vector Addr 8 => v[7]) r.restored)
  · rw [savedGpr,savedGpr,x24 after,x24 before]
    exact congrArg some (r.untouched 24 (by decide))
  · rw [savedGpr,savedGpr,x25 after,x25 before]
    exact congrArg some (r.untouched 25 (by decide))
  · rw [savedGpr,savedGpr,x26 after,x26 before]
    exact congrArg some (r.untouched 26 (by decide))
  · rw [savedGpr,savedGpr,x27 after,x27 before]
    exact congrArg some (r.untouched 27 (by decide))

theorem kept (before : RegistersAgree m s) (after : RegistersAgree t out)
    {msg : Crypto.Reference.ByteList} (r : CallResult s out msg) (f : Resident m t) :
    Kept m t := by
  refine ⟨?_,f.tags,f.effects,f.cycles,f.choices,f.retains⟩
  intro a ha
  by_cases sys : IsSystemRegister a
  · exact f.system a sys
  have two : a = .x3 ∨ a = .x4 := by
    cases a <;> first | contradiction | exact Or.inl rfl | exact Or.inr rfl | exact False.elim (sys (by decide))
  rcases two with rfl|rfl
  · rw [x3 after,x3 before,r.untouched 3 (by decide)]
  · rw [x4 after,x4 before,r.untouched 4 (by decide)]

theorem returned (e : Entry p base m perm)
    (before : Match (scope p base m) (start p base m) s) (after : Match (scope p base m) t out)
    (r : CallResult s out (message p m)) (f : Frame (scope p base m) (start p base m) t) :
    ShaReturn p (start p base m) t := by
  refine ⟨?_,?_,?_,saved before.regs after.regs r,?_,kept before.regs after.regs r f.1,?_⟩
  · rw [after.regs.pc,r.pc,x1 before.regs]
  · rw [x2 after.regs,x2 before.regs,r.sp]
  · rw [x10 after.regs,r.status]; rfl
  · have size : (message p m).bytes.size ≤ 7440 := by rw [count]; exact e.layout.2.2.2.2.2.2.2.1
    have proof := digestAt_eq s out (message p m) (by omega) r
    rw [Bridge.digest_eq] at proof
    unfold tlsPointer start
    rw [entered_output,entered_input]
    change dataBytes p t (tlsPointer m + 616) 32 =
      (digest p (entered (profile := .current) p m base) (tlsPointer m + 704)).toList
    rw [digest_before_callee e.toEntryConditions]
    change _ = (EthLib.Cryptography.Hash.Sha256.hash32 (message p m).bytes).toList
    rw [← proof,← reg11 before]
    apply List.ext_getElem
    · simp [dataBytes]
    · intro i hi hj
      simp [dataBytes,digestAt,Crypto.ARM64.Imported.memoryBytes32,show
        (view p t).byteAt = out.mem.read8 from funext after.mirror]
  · intro i hi
    apply f.2
    intro a hit eq
    apply hi
    unfold start
    rw [entered_writes,← eq]
    exact hit.imp (owned p) (owned p)

#print axioms returned
end Quic.TlsHash.RISCV64.Native
