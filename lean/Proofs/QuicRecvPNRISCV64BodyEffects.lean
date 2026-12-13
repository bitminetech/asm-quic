import Proofs.QuicRecvPNRISCV64Visible
import Proofs.QuicRecvPNRISCV64Plan

noncomputable section
namespace Quic.RecvPN.RISCV64
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxHeartbeats 500000

def insertBodyEvents (l : Load .linuxRV) (g : Guest) (i : Nat) : List Access :=
  insertSetupEvents l g ++ [event (addr l.actualEntry 162) 4] ++ insertRunEvents l g i

theorem performInsert {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    {i : Nat} {s : RAMMachine} (head : InsertHead l g i s)
    (legal : (machineCount g).toNat ≤ 12) (bound : i ≤ (machineCount g).toNat) :
    ∃ t, Fragment l g s (insertBodyEvents l g i) [insertCall l g i] t ∧ PublishHead l g 166 t ∧
      OutsideAgree g (bytesAt g t) (insertRunImage g i (entryBytes g)) := by
  obtain ⟨a, setup, prepared⟩ := setupInsert loaded head
  obtain ⟨b, call, entered⟩ := enterInsert loaded prepared (by omega)
  obtain ⟨t, body, finish, bytes⟩ := runInsert loaded entered legal bound
  have allowed : i ≤ insertCursor g ∨ i = 12 := by unfold insertCursor; omega
  exact ⟨t, (setup.append call).append body, finish,
    bytes.outside.trans ((visibleFrame entered.outside).insert loaded i allowed)⟩

def lowerImage (g : Guest) (mem : ByteMemory) (i value : Nat) : ByteMemory :=
  wordStore mem (slotAddress g.layout.space.base.toNat i) value

def bridgeImageRV (g : Guest) (i : Nat) : ByteMemory :=
  removalTailImage g.layout.space.base.toNat (machineCount g).toNat (i + 1) ((machineCount g).toNat - (i + 1) - 1)
    (lowerImage g (entryBytes g) i (lowerWord g (i + 1)).toNat)

def belowEvents (l : Load .linuxRV) (g : Guest) (i : Nat) : List Access :=
  belowStartEvents l g i ++
    if i + 1 < (machineCount g).toNat then
      bridgeTestEvents l g i ++
        if bridgeAdjacent g i then removeSetupEvents l g i ++ [event (addr l.actualEntry 122) 4] ++
          removeRunEvents l g (i + 1) else []
    else []

def belowCalls (l : Load .linuxRV) (g : Guest) (i : Nat) : List Call :=
  if i + 1 < (machineCount g).toNat ∧ bridgeAdjacent g i then [removeCall l g (i + 1)] else []

def belowImage (g : Guest) (i : Nat) : ByteMemory :=
  if i + 1 < (machineCount g).toNat ∧ bridgeAdjacent g i then bridgeImageRV g i
  else lowerImage g (entryBytes g) i (machinePacket g).toNat

theorem lowerCount {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    {before t : RAMMachine} {i : Nat} (h : OutsideAgree g (bytesAt g before) (entryBytes g))
    (image : BytesAgree (bytesAt g t) (lowerImage g (bytesAt g before) i (machinePacket g).toNat)) :
    liveWord g t (addr g.layout.space.base countOffset) = machineCount g := by
  apply BitVec.eq_of_toNat_eq
  simp only [countOffset]
  rw [wordReadBytes g t _ (countNoWrap loaded), initialCount loaded]
  have limit := spaceSizeBound loaded
  change g.layout.space.base.toNat + 496 ≤ 2^64 at limit
  rw [addrNat _ 72 (by omega)]
  unfold readWord
  apply congrArg List.sum
  apply List.map_congr_left
  intro j hj
  have lane := List.mem_range.mp hj
  let p := g.layout.space.base.toNat + 72 + j
  have access := spaceVisible loaded p (by dsimp [p]; omega) (by dsimp [p]; omega)
  change (bytesAt g t p).toNat * 256 ^ j = (entryBytes g p).toNat * 256 ^ j
  rw [image _ access.1]
  have far : ¬ (slotAddress g.layout.space.base.toNat i ≤ p ∧ p < slotAddress g.layout.space.base.toNat i + 8) := by
    unfold p slotAddress rangesOffset
    omega
  rw [lowerImage,wordStore,if_neg far,h _ access.1 access.2]

theorem storeOverride (mem : ByteMemory) (p x y : Nat) :
    wordStore (wordStore mem p x) p y = wordStore mem p y := by
  funext q
  by_cases written : p ≤ q ∧ q < p + 8 <;> simp [wordStore,written]

theorem performBelow {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    {i : Nat} {s : RAMMachine} (head : CellHead l g 86 i s)
    (active : i < (machineCount g).toNat) (legal : (machineCount g).toNat ≤ 12) :
    ∃ t, Fragment l g s (belowEvents l g i) (belowCalls l g i) t ∧
      PublishHead l g 166 t ∧ OutsideAgree g (bytesAt g t) (belowImage g i) := by
  obtain ⟨a, early, started⟩ := belowStart loaded head active legal
  have initial := visibleFrame head.scan.prepared.outside
  have first : OutsideAgree g (bytesAt g a) (lowerImage g (entryBytes g) i (machinePacket g).toNat) :=
    fun q valid outside => (started.bytes q valid).trans (initial.store _ _ q valid outside)
  by_cases next : i + 1 < (machineCount g).toNat
  · rw [if_pos next] at started
    obtain ⟨b, test, bytes, routed⟩ := bridgeTest loaded started (by omega)
    by_cases adj : bridgeAdjacent g i
    · rw [if_pos adj] at routed
      have aCount := lowerCount loaded initial started.bytes
      have bCount : liveWord g b (addr g.layout.space.base countOffset) = machineCount g := by
        apply BitVec.eq_of_toNat_eq
        simp only [countOffset]
        rw [wordReadBytes g b _ (countNoWrap loaded), bytes, ← wordReadBytes g a _ (countNoWrap loaded), show liveWord g a (addr g.layout.space.base 72) = machineCount g from aCount]
      obtain ⟨c, u, args, ready, patch, staging⟩ := setupRemove loaded routed (by omega) bCount
      obtain ⟨d, call, entered, linkedBytes⟩ := enterRemove loaded ready (by omega)
      obtain ⟨t, callee, finish, final⟩ := runRemove loaded entered legal next
      have inSpace : OutsideAgree g (bytesAt g d) (bytesAt g u) := by
        intro q _ out
        rw [linkedBytes]
        unfold bytesAt
        rw [staging _ out]
      have trailed : OutsideAgree g (bytesAt g u) (lowerImage g (entryBytes g) i (lowerWord g (i + 1)).toNat) := by
        have afterPatch : OutsideAgree g (bytesAt g u) (lowerImage g (bytesAt g b) i (lowerWord g (i + 1)).toNat) :=
          fun q valid _ => patch q valid
        apply afterPatch.trans
        rw [bytes]
        have h := first.store (slotAddress g.layout.space.base.toNat i) (lowerWord g (i + 1)).toNat
        rw [show wordStore (lowerImage g (entryBytes g) i (machinePacket g).toNat)
            (slotAddress g.layout.space.base.toNat i) (lowerWord g (i + 1)).toNat =
            lowerImage g (entryBytes g) i (lowerWord g (i + 1)).toNat from storeOverride _ _ _ _] at h
        exact h
      refine ⟨t, ?_, finish, ?_⟩
      · simp only [belowEvents, belowCalls, next, adj, and_self, if_true]
        exact early.append (test.append ((args.append call).append callee))
      · simp only [belowImage, next, adj, and_self, if_true, bridgeImageRV]
        exact final.outside.trans ((inSpace.trans trailed).remove loaded _ _ _ (by omega))
    · rw [if_neg adj] at routed
      refine ⟨b, ?_, routed, ?_⟩
      · simp only [belowEvents, belowCalls, next, adj, and_false, if_true, if_false, List.append_nil]
        exact early.append test
      · simpa only [belowImage, adj, and_false, if_false, bytes] using first
  · rw [if_neg next] at started
    refine ⟨a, ?_, started.publish, ?_⟩
    · simpa only [belowEvents, belowCalls, next, false_and, if_false, List.append_nil] using early
    · simpa only [belowImage, next,false_and,if_false] using first

end Quic.RecvPN.RISCV64
