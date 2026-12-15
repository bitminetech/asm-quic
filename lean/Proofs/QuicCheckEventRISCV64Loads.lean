import Proofs.QuicCheckEventRISCV64Dispatch

noncomputable section
namespace Quic.CheckEvent.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (reg mappedRead)
open Quic.Baseline (Region)
open Quic.HeapAlloc.Registered (inside)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs Agrees)
open Quic.SetLossTimer.RFC9002 (Prefix First)
open Quic.StreamLoss.RVBody (executeBody Site)
set_option maxRecDepth 23000
set_option maxHeartbeats 2200000
variable {c : Call} {s t u : RAMMachine} {es : List Obs}


set_option linter.unusedSimpArgs false
open Sail.ConcurrencyInterfaceV1.PreSail
theorem read4 (h : Live c s) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 4)) :
    Route c s [load c.g.d.a 4 c.g.d.a.room 8] (write c s 8 .x7 (num c.g.d.a.count)) := by
  have scope : CanRead .linuxRV c.g.d.a c.g.d.a.room 8 :=
    .inl ⟨rfl,.inl rfl⟩
  have value : wordsAt c s c.g.d.a.room = (num c.g.d.a.count) := roomValue h
  let z := phase c s 8
  have rd : (rX_bits (.Regidx 11)).run z = .ok c.g.d.a.room z := by
    have ptr : z.regs.get? .x11 = some c.g.d.a.room := (read_put_other _ _ _ _ (by decide)).trans h.room
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ ptr]
  refine tick (i := 4) (t := setReg z .x7 (num c.g.d.a.count)) 2 (by decide) rfl (by decide) pc
    h.kept.st 8 (by decide +kernel) _ ?_ ?_ (fun _ _ bad => by cases bad)
    ?_ ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))
  · unfold observe load reg;rw [h.room];rfl
  · intro v n eq
    change some (c.g.d.a.room,8) = some (v,n) at eq
    cases eq
    exact scope
  · have addr : c.g.d.a.room + sign_extend (m := 64) (0 : BitVec 12) = c.g.d.a.room := BitVec.add_zero _
    have align : c.g.d.a.room.toNat % 8 = 0 := by
      exact c.g.d.aligned.2.1
    exact loadWord c (h.kept.phaseAt 8).st 0 _ (.Regidx 7) _ rd
      (by rw [addr];exact scope) (by rw [addr];exact align) (by
        rw [addr]
        have e : mappedBytes (mapping c.g z) c.g.d.a.room 8 = (num c.g.d.a.count) := value
        rw [e];rfl)

theorem read14 (h : Live c s) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 14))
    (fits : 0 + 8 ≤ c.g.d.a.count) :
    Route c s [load c.g.d.a 14 c.g.d.a.event 8] (write c s 18 .x28 (field c 0)) := by
  have scope : CanRead .linuxRV c.g.d.a c.g.d.a.event 8 :=
    by simpa [atByte] using fieldRead c.g.d fits (by decide)
  have value : wordsAt c s c.g.d.a.event = (field c 0) := by simpa [atByte] using fieldValue h fits
  let z := phase c s 18
  have rd : (rX_bits (.Regidx 10)).run z = .ok c.g.d.a.event z := by
    have ptr : z.regs.get? .x10 = some c.g.d.a.event := (read_put_other _ _ _ _ (by decide)).trans h.event
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ ptr]
  refine tick (i := 14) (t := setReg z .x28 (field c 0)) 5 (by decide) rfl (by decide) pc
    h.kept.st 18 (by decide +kernel) _ ?_ ?_ (fun _ _ bad => by cases bad)
    ?_ ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))
  · unfold observe load reg;rw [h.event];rfl
  · intro v n eq
    change some (c.g.d.a.event,8) = some (v,n) at eq
    cases eq
    exact scope
  · have addr : c.g.d.a.event + sign_extend (m := 64) (0 : BitVec 12) = c.g.d.a.event := BitVec.add_zero _
    have align : c.g.d.a.event.toNat % 8 = 0 := by
      exact c.g.d.aligned.1
    exact loadWord c (h.kept.phaseAt 18).st 0 _ (.Regidx 28) _ rd
      (by rw [addr];exact scope) (by rw [addr];exact align) (by
        rw [addr]
        have e : mappedBytes (mapping c.g z) c.g.d.a.event 8 = (field c 0) := value
        rw [e];rfl)

theorem read34 (h : Live c s) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 34))
    (fits : 8 + 8 ≤ c.g.d.a.count) :
    Route c s [load c.g.d.a 34 (c.g.d.a.event+8) 8] (write c s 38 .x5 (field c 8)) := by
  have scope : CanRead .linuxRV c.g.d.a (c.g.d.a.event+8) 8 :=
    fieldRead c.g.d fits (by decide)
  have value : wordsAt c s (c.g.d.a.event+8) = (field c 8) := fieldValue h fits
  let z := phase c s 38
  have rd : (rX_bits (.Regidx 10)).run z = .ok c.g.d.a.event z := by
    have ptr : z.regs.get? .x10 = some c.g.d.a.event := (read_put_other _ _ _ _ (by decide)).trans h.event
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ ptr]
  refine tick (i := 34) (t := setReg z .x5 (field c 8)) 10 (by decide) rfl (by decide) pc
    h.kept.st 38 (by decide +kernel) _ ?_ ?_ (fun _ _ bad => by cases bad)
    ?_ ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))
  · unfold observe load reg;rw [h.event];rfl
  · intro v n eq
    change some ((c.g.d.a.event+8),8) = some (v,n) at eq
    cases eq
    exact scope
  · have addr : c.g.d.a.event + sign_extend (m := 64) (8 : BitVec 12) = (c.g.d.a.event+8) := rfl
    have align : (c.g.d.a.event+8).toNat % 8 = 0 := by
      have := c.g.d.aligned.1
      rw [BitVec.toNat_add,show (8 : Address).toNat = 8 from rfl]
      omega
    exact loadWord c (h.kept.phaseAt 38).st 8 _ (.Regidx 5) _ rd
      (by rw [addr];exact scope) (by rw [addr];exact align) (by
        rw [addr]
        have e : mappedBytes (mapping c.g z) (c.g.d.a.event+8) 8 = (field c 8) := value
        rw [e];rfl)

theorem read90 (h : Live c s) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 90))
    (fits : 56 + 8 ≤ c.g.d.a.count) :
    Route c s [load c.g.d.a 90 (c.g.d.a.event+56) 8] (write c s 94 .x5 (field c 56)) := by
  have scope : CanRead .linuxRV c.g.d.a (c.g.d.a.event+56) 8 :=
    fieldRead c.g.d fits (by decide)
  have value : wordsAt c s (c.g.d.a.event+56) = (field c 56) := fieldValue h fits
  let z := phase c s 94
  have rd : (rX_bits (.Regidx 10)).run z = .ok c.g.d.a.event z := by
    have ptr : z.regs.get? .x10 = some c.g.d.a.event := (read_put_other _ _ _ _ (by decide)).trans h.event
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ ptr]
  refine tick (i := 90) (t := setReg z .x5 (field c 56)) 28 (by decide) rfl (by decide) pc
    h.kept.st 94 (by decide +kernel) _ ?_ ?_ (fun _ _ bad => by cases bad)
    ?_ ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))
  · unfold observe load reg;rw [h.event];rfl
  · intro v n eq
    change some ((c.g.d.a.event+56),8) = some (v,n) at eq
    cases eq
    exact scope
  · have addr : c.g.d.a.event + sign_extend (m := 64) (56 : BitVec 12) = (c.g.d.a.event+56) := rfl
    have align : (c.g.d.a.event+56).toNat % 8 = 0 := by
      have := c.g.d.aligned.1
      rw [BitVec.toNat_add,show (56 : Address).toNat = 56 from rfl]
      omega
    exact loadWord c (h.kept.phaseAt 94).st 56 _ (.Regidx 5) _ rd
      (by rw [addr];exact scope) (by rw [addr];exact align) (by
        rw [addr]
        have e : mappedBytes (mapping c.g z) (c.g.d.a.event+56) 8 = (field c 56) := value
        rw [e];rfl)

theorem read126 (h : Live c s) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 126))
    (fits : 64 + 8 ≤ c.g.d.a.count) :
    Route c s [load c.g.d.a 126 (c.g.d.a.event+64) 8] (write c s 130 .x5 (field c 64)) := by
  have scope : CanRead .linuxRV c.g.d.a (c.g.d.a.event+64) 8 :=
    fieldRead c.g.d fits (by decide)
  have value : wordsAt c s (c.g.d.a.event+64) = (field c 64) := fieldValue h fits
  let z := phase c s 130
  have rd : (rX_bits (.Regidx 10)).run z = .ok c.g.d.a.event z := by
    have ptr : z.regs.get? .x10 = some c.g.d.a.event := (read_put_other _ _ _ _ (by decide)).trans h.event
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ ptr]
  refine tick (i := 126) (t := setReg z .x5 (field c 64)) 39 (by decide) rfl (by decide) pc
    h.kept.st 130 (by decide +kernel) _ ?_ ?_ (fun _ _ bad => by cases bad)
    ?_ ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))
  · unfold observe load reg;rw [h.event];rfl
  · intro v n eq
    change some ((c.g.d.a.event+64),8) = some (v,n) at eq
    cases eq
    exact scope
  · have addr : c.g.d.a.event + sign_extend (m := 64) (64 : BitVec 12) = (c.g.d.a.event+64) := rfl
    have align : (c.g.d.a.event+64).toNat % 8 = 0 := by
      have := c.g.d.aligned.1
      rw [BitVec.toNat_add,show (64 : Address).toNat = 64 from rfl]
      omega
    exact loadWord c (h.kept.phaseAt 130).st 64 _ (.Regidx 5) _ rd
      (by rw [addr];exact scope) (by rw [addr];exact align) (by
        rw [addr]
        have e : mappedBytes (mapping c.g z) (c.g.d.a.event+64) 8 = (field c 64) := value
        rw [e];rfl)

theorem read168 (h : Live c s) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 168))
    (fits : 24 + 8 ≤ c.g.d.a.count) :
    Route c s [load c.g.d.a 168 (c.g.d.a.event+24) 8] (write c s 172 .x5 (field c 24)) := by
  have scope : CanRead .linuxRV c.g.d.a (c.g.d.a.event+24) 8 :=
    fieldRead c.g.d fits (by decide)
  have value : wordsAt c s (c.g.d.a.event+24) = (field c 24) := fieldValue h fits
  let z := phase c s 172
  have rd : (rX_bits (.Regidx 10)).run z = .ok c.g.d.a.event z := by
    have ptr : z.regs.get? .x10 = some c.g.d.a.event := (read_put_other _ _ _ _ (by decide)).trans h.event
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ ptr]
  refine tick (i := 168) (t := setReg z .x5 (field c 24)) 51 (by decide) rfl (by decide) pc
    h.kept.st 172 (by decide +kernel) _ ?_ ?_ (fun _ _ bad => by cases bad)
    ?_ ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))
  · unfold observe load reg;rw [h.event];rfl
  · intro v n eq
    change some ((c.g.d.a.event+24),8) = some (v,n) at eq
    cases eq
    exact scope
  · have addr : c.g.d.a.event + sign_extend (m := 64) (24 : BitVec 12) = (c.g.d.a.event+24) := rfl
    have align : (c.g.d.a.event+24).toNat % 8 = 0 := by
      have := c.g.d.aligned.1
      rw [BitVec.toNat_add,show (24 : Address).toNat = 24 from rfl]
      omega
    exact loadWord c (h.kept.phaseAt 172).st 24 _ (.Regidx 5) _ rd
      (by rw [addr];exact scope) (by rw [addr];exact align) (by
        rw [addr]
        have e : mappedBytes (mapping c.g z) (c.g.d.a.event+24) 8 = (field c 24) := value
        rw [e];rfl)

theorem read198 (h : Live c s) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 198))
    (fits : 24 + 8 ≤ c.g.d.a.count) :
    Route c s [load c.g.d.a 198 (c.g.d.a.event+24) 8] (write c s 202 .x5 (field c 24)) := by
  have scope : CanRead .linuxRV c.g.d.a (c.g.d.a.event+24) 8 :=
    fieldRead c.g.d fits (by decide)
  have value : wordsAt c s (c.g.d.a.event+24) = (field c 24) := fieldValue h fits
  let z := phase c s 202
  have rd : (rX_bits (.Regidx 10)).run z = .ok c.g.d.a.event z := by
    have ptr : z.regs.get? .x10 = some c.g.d.a.event := (read_put_other _ _ _ _ (by decide)).trans h.event
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ ptr]
  refine tick (i := 198) (t := setReg z .x5 (field c 24)) 60 (by decide) rfl (by decide) pc
    h.kept.st 202 (by decide +kernel) _ ?_ ?_ (fun _ _ bad => by cases bad)
    ?_ ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))
  · unfold observe load reg;rw [h.event];rfl
  · intro v n eq
    change some ((c.g.d.a.event+24),8) = some (v,n) at eq
    cases eq
    exact scope
  · have addr : c.g.d.a.event + sign_extend (m := 64) (24 : BitVec 12) = (c.g.d.a.event+24) := rfl
    have align : (c.g.d.a.event+24).toNat % 8 = 0 := by
      have := c.g.d.aligned.1
      rw [BitVec.toNat_add,show (24 : Address).toNat = 24 from rfl]
      omega
    exact loadWord c (h.kept.phaseAt 202).st 24 _ (.Regidx 5) _ rd
      (by rw [addr];exact scope) (by rw [addr];exact align) (by
        rw [addr]
        have e : mappedBytes (mapping c.g z) (c.g.d.a.event+24) 8 = (field c 24) := value
        rw [e];rfl)

end Quic.CheckEvent.RVBody
