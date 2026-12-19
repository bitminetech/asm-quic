import Proofs.QuicTPReadRISCV64DecodeWindow
import Proofs.QuicTPReadRISCV64Empty

noncomputable section
namespace Quic.TPRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPRead.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.Vget (relativeAddress)
open Quic.Put24.Contract (Profile)
variable {t : RAMMachine}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

variable {q : Pending}

theorem savedProtected (a : Invocation) :
    Protected .linuxRV (saved a.initial) := by
  intro d hd
  have layout : stageOffset .linuxRV = 176 := by rfl
  rw [layout]
  simp [saved] at hd
  omega

theorem LoopAt.back {off : Nat} {k : ReadKind} {src stop : Address} {data : Wire}
    (h : LoopAt l a s off cur wire q) (e : Loaded l a)
    (b : Back l a k s t src stop data) :
    LoopAt l a t (callOffset k+4) cur wire q := by
  have mem := h.mem.transfer e.geometry (savedProtected a) b.reply.args.change
  exact ⟨b.pc,b.sp,b.kept.word (by decide) h.conn,b.kept.word (by decide) h.cursor,
    b.kept.word (by decide) h.stop,b.kept.word (by decide) h.seen,mem⟩

set_option linter.unusedSimpArgs false
private abbrev rr : BitVec 5 → regidx := .Regidx
private abbrev cr : BitVec 3 → cregidx := .Cregidx

private theorem decodedReg (word : BitVec 5) (s : RAMMachine) :
    (encdec_reg_backwards word).run s = .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

theorem tagMoveDecode0 (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 70).run s = .ok (.C_MV (rr 10,rr 19)) s := by
  change (encdec_compressed_backwards 0x854e).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem tagMoveDecode1 (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 72).run s = .ok (.C_MV (rr 11,rr 20)) s := by
  change (encdec_compressed_backwards 0x85d2).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

def tagMoves (b : Buffers) : List Event :=
  [⟨b.entry+70,fetchWidth (address b.entry 70) 70,[]⟩,⟨b.entry+72,fetchWidth (address b.entry 72) 72,[]⟩]

theorem tagStart (e : Loaded l a) (c : Children RAMMachine)
    (h : LoopAt l a s 70 cur wire q) :
    ∃ t, Route engine .linuxRV a.b c ((tagMoves a.b).map Observation.step) s t ∧
      LoopAt l a t 74 cur wire q ∧ HasWord t 10 cur ∧ HasWord t 11 a.b.stop := by
  obtain ⟨r0,p1⟩ := one_add e h.pc (lhs := 0) (rhs := 19) (dst := 10) (by decide +kernel)
    (tagMoveDecode0 s (e.controls _ h.pc.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl h.cursor rfl
  rw [show (0 : Address) + cur = cur by simp] at r0 p1
  let u := regStep l.actualEntry 70 s 10 cur
  change At (a := a) l u 72 at p1
  have src : HasWord u 10 cur := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_add e p1 (lhs := 0) (rhs := 20) (dst := 11) (by decide +kernel)
    (tagMoveDecode1 u (e.controls _ p1.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl (h.stop.regKeep (by decide)) rfl
  rw [show (0 : Address) + a.b.stop = a.b.stop by simp] at r1 p2
  let v := regStep l.actualEntry 72 u 11 a.b.stop
  change At (a := a) l v 74 at p2
  have path : Path engine .linuxRV a.b (tagMoves a.b) s v := by
    have log : [observe (address l.actualEntry 70) 70 s,observe (address l.actualEntry 72) 72 u] = tagMoves a.b := by
      rw [← e.located.entry];rfl
    rw [← log]
    exact r0.path.append r1.path
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  have scope : Scoped .linuxRV a.b (tagMoves a.b) :=
    .cons (e.geometry.observed (d := 70) (by change 70 + _ ≤ 1088;have := (fw 70).2;omega) (fw 70).1 noAccess)
      (.cons (e.geometry.observed (d := 72) (by change 72 + _ ≤ 1088;have := (fw 72).2;omega) (fw 72).1 noAccess) .empty)
  exact ⟨v,.block path scope,⟨p2,
    (h.sp.regKeep (by decide)).regKeep (by decide),(h.conn.regKeep (by decide)).regKeep (by decide),
    (h.cursor.regKeep (by decide)).regKeep (by decide),(h.stop.regKeep (by decide)).regKeep (by decide),
    (h.seen.regKeep (by decide)).regKeep (by decide),h.mem⟩,src.regKeep (by decide),word_set (validReg _ (by decide)) _⟩

end Quic.TPRead.RISCV64
