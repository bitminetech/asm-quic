import Proofs.QuicOnClientHelloRISCV64Encodings

noncomputable section
namespace Quic.OnClientHello.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.OnClientHello.Registered

set_option maxRecDepth 50000
set_option maxHeartbeats 12000000

variable (s : RAMMachine)
    (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (cfi : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (mul : (currentlyEnabled .Ext_M).run s = .ok true s)
    (zmmul : (currentlyEnabled .Ext_Zmmul).run s = .ok true s)

private theorem covered9 : ((rvSites.drop 333).take 37).all covered = true := by
  decide +kernel

private theorem covered10 : ((rvSites.drop 370).take 37).all covered = true := by
  decide +kernel

private theorem covered11 : ((rvSites.drop 407).take 37).all covered = true := by
  decide +kernel

private theorem covered12 : ((rvSites.drop 444).take 37).all covered = true := by
  decide +kernel

private theorem covered13 : (rvSites.drop 481).all covered = true := by
  decide +kernel

theorem coverage :
    ∀ off ∈ rvSites, encoding off ∈ dictionary ∧ off % 2 = 0 ∧
      off + 4 ≤ (fetchImage .linuxRV).length := by
  have test : rvSites.all covered = true :=
    joinChecks covered0 (joinChecks covered1 (joinChecks covered2 (joinChecks covered3 (joinChecks covered4 (joinChecks covered5 (joinChecks covered6 (joinChecks covered7 (joinChecks covered8 (joinChecks covered9 (joinChecks covered10 (joinChecks covered11 (joinChecks covered12 covered13))))))))))))
  intro off h
  exact of_decide_eq_true (List.all_eq_true.mp test off h)

include zca cfi mul zmmul in
theorem decoded {off : Nat} (h : off ∈ rvSites) :
    Accepted s (encoding off) ∧ off % 2 = 0 ∧ off + 4 ≤ (fetchImage .linuxRV).length := by
  obtain ⟨mem,even,fit⟩ := coverage off h
  have table : (certified s zca cfi mul zmmul).map Subtype.val = dictionary := by rfl
  rw [← table] at mem
  obtain ⟨item,_,eq⟩ := List.mem_map.mp mem
  exact ⟨eq ▸ item.property, even, fit⟩

end Quic.OnClientHello.RISCV64
