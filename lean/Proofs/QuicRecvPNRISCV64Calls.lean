import Proofs.QuicRecvPNRISCV64Public

noncomputable section
namespace Quic.RecvPN.RISCV64
open Quic.RISCV64.LinuxRAM
open Quic.Put24.Contract (Load)
open Linked (addr)

private theorem stackAligned {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g) :
    (frameBase g).toNat % 16 = 0 := by
  have h := loaded.geom.stackAligned
  have base := loaded.geom.stackBase
  change g.stack.toNat % 16 = 0 at h
  rw [frameBaseNat loaded]
  omega

private theorem insertReady {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    (legal : (machineCount g).toNat ≤ 12) {i : Nat} (active : i ≤ (machineCount g).toNat) :
    CallReady l g.layout g.stack (view model g) (insertCall l g i) := by
  have site : addr l.actualEntry 162 = Linked.insertCall l := by
    rw [l.entryIdentity, loaded.identity.1]
    change 0x54540#64 + l.slide + 162 = 0x545e2#64 + l.slide
    bv_omega
  exact ⟨rfl,initialCount loaded,legal,stackAligned loaded,frameSlotAligned loaded 112 (by decide) (by decide),
    frameSlotFits loaded 112 (by decide),rfl,site,
    by rw [← site,addrPlus]; rfl,active,frameSlotAligned loaded 120 (by decide) (by decide),
    frameSlotFits loaded 120 (by decide),initialPacket loaded⟩

private theorem removeReady {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    (legal : (machineCount g).toNat ≤ 12) {i : Nat} (active : i < (machineCount g).toNat) :
    CallReady l g.layout g.stack (view model g) (removeCall l g i) := by
  have site : addr l.actualEntry 122 = Linked.removeCall l := by
    rw [l.entryIdentity, loaded.identity.1]
    change 0x54540#64 + l.slide + 122 = 0x545ba#64 + l.slide
    bv_omega
  exact ⟨rfl,initialCount loaded,legal,stackAligned loaded,frameSlotAligned loaded 112 (by decide) (by decide),
    frameSlotFits loaded 112 (by decide),rfl,site,by rw [← site,addrPlus]; rfl,active⟩

theorem executionCallReady :
    Across model (fun l g _ cs _ => ∀ c ∈ cs, CallReady l g.layout g.stack (view model g) c) := by
  intro l g es cs t loaded ran c mem
  rw [(modelRun loaded ran).2.1,receiverCalls] at mem
  split at mem
  · rename_i h
    have legal : (machineCount g).toNat ≤ 12 := of_decide_eq_true h
    let p := scanChoice g 0 (machineCount g).toNat
    change c ∈ actionCalls l g p.1 p.2 at mem
    have limit : p.1 ≤ (machineCount g).toNat := by
      rcases choiceBounds g 0 (machineCount g).toNat with ⟨_,eq⟩ | ⟨_,_,lt⟩
      · exact Nat.le_of_eq (by simpa only [Nat.zero_add] using eq)
      · exact Nat.le_of_lt (by simpa only [Nat.zero_add] using lt)
    unfold actionCalls at mem
    split at mem
    · simp at mem
    split at mem
    · split at mem
      · simp at mem
      · have eq := List.mem_singleton.mp mem
        subst c
        exact insertReady loaded legal limit
    split at mem
    · unfold belowCalls at mem
      split at mem
      · rename_i bridge
        have eq := List.mem_singleton.mp mem
        subst c
        exact removeReady loaded legal bridge.1
      · simp at mem
    · have eq := List.mem_singleton.mp mem
      subst c
      exact insertReady loaded legal limit
  · simp at mem

end Quic.RecvPN.RISCV64
