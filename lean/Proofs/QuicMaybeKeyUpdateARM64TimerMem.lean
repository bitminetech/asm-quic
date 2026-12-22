import Proofs.QuicMaybeKeyUpdateARM64TimerEntry

namespace Quic.MaybeKeyUpdate.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash (offset addOffset)
open Quic.HkdfExtract (within atByte inside)
open Quic.KeyUpdate (Outside Framed Covers writable)
open Quic.ExpandLabel.ARM64 (OS)
open Quic.TPWrite.ARM64.Access (Retained)
open Quic.NextRxKeys.ARM64 (wordRead)

set_option maxRecDepth 25000
set_option maxHeartbeats 350000
variable {base delta a p : Address} {s t u v x y : State} {os : OS} {k : Nat}

open Quic.PhaseStart.ARM64 (stackBase prefixMemory throughCallMemory expectedMemory nextPN snapshot ptoInputs Runs)
open Quic.PTOPeriodUncapped.ARM64 (ptr)
open Quic.TPWrite.ARM64.Access (store64)
open Quic.CrxTouches.Registered (read64)

def timerWords (q : Clock) : Quic.PTOPeriodUncapped.PublicWords := ⟨2,q.smooth,q.variance,q.maxDelay,q.count⟩

theorem Called.values (c : Called base s u v) :
    let q := clock (reg s 19) (reg s 27) v.mem.read8
    nextPN v = q.nextPN ∧ snapshot v = q.now ∧ ptoInputs v = timerWords q := by
  simp only [nextPN,snapshot,ptoInputs,c.conn,c.now,wordRead]
  exact ⟨rfl,rfl,rfl⟩

theorem Called.public (c : Called base s u v) (e : Entry base s) (h : Changed base s t u) :
    snapshot v = (timing s).now ∧ ptoInputs v = timerWords (timing s) := by
  have f : Framed (bottom s) 1920 (pointers base s) s.mem.read8 v.mem.read8 := by
    intro a off' w
    simp only [c.mem,Memory.read8,h.cells a ((off e).mpr off') w]
  have same : clock (reg s 19) (reg s 27) v.mem.read8 = timing s := clockEq (p:=pointers base s) (m:=s.mem.read8) (t:=v.mem.read8) e.layout f
  have same' := c.values.2
  exact ⟨same'.1.trans (congrArg Clock.now same),same'.2.trans (congrArg timerWords same)⟩

theorem storeOutside (m : Memory) (p x z : Address) (fit : p.toNat+8 ≤ 2^64)
    (far : ¬within p 8 x) : (m.write64 p z).cells x = m.cells x := by
  apply write64_outside
  rintro i hi rfl
  exact far (inside fit hi)

theorem Called.stackOutside (c : Called base s u v) (e : Entry base s) {i : Nat} (hi : i+8 ≤ 48)
    {x : Address} (far : ¬within (stackBase v) 48 x) (m : Memory) (z : Address) :
    (m.write64 (atByte (stackBase v) i) z).cells x = m.cells x := by
  have pos := Quic.DeriveKeys.pos (c.valid e) (i:=i) (by omega)
  have := c.valid e
  apply storeOutside _ _ _ _ (by omega)
  unfold within at *
  omega

theorem Called.kept (c : Called base s u v) (e : Entry base s)
    {x : Address} (far : ¬within (stackBase v) 48 x) :
    (throughCallMemory v).cells x = (prefixMemory v).cells x := by
  unfold throughCallMemory
  split
  · rfl
  · exact c.stackOutside e (i:=40) (by decide) far _ _

theorem Called.first (c : Called base s u v) (e : Entry base s) :
    (throughCallMemory v).read64 (ptr v 0+2024) = nextPN v := by
  refine Eq.trans (b:= (prefixMemory v).read64 (ptr v 0+2024)) ?_ (word_roundtrip _ _ _)
  apply read64_agrees
  intro i hi
  apply c.kept e
  rw [c.conn]
  exact fun w => (e.layout.part (i:=2024) (k:=8) (by decide) (by decide)).away hi (c.cover e _ w)

theorem Called.body (c : Called base s u v) (e : Entry base s)
    {x : Address} (far : ¬within (stackBase v) 48 x) (off : ¬within (reg s 19+2024) 8 x) :
    (throughCallMemory v).cells x = v.mem.cells x := by
  rw [c.kept e far]
  unfold prefixMemory
  dsimp only
  have fit : (ptr v 0+2024).toNat+8 ≤ 2^64 := by
    rw [c.conn];exact (e.layout.part (i:=2024) (k:=8) (by decide) (by decide)).bound
  have no : ¬within (ptr v 0+2024) 8 x := by rw [c.conn];exact off
  unfold Quic.PhaseStart.phaseFirstOffset
  rw [storeOutside _ _ _ _ fit no]
  refine (c.stackOutside e (i:=32) (by decide) far _ _).trans ?_
  refine (c.stackOutside e (i:=24) (by decide) far _ _).trans ?_
  refine (c.stackOutside e (i:=16) (by decide) far _ _).trans ?_
  refine (c.stackOutside e (i:=8) (by decide) far _ _).trans ?_
  have := c.valid e
  apply storeOutside _ _ _ _ (by omega)
  unfold within at *
  omega

theorem Called.permissions (v : State) : Retained v.mem (expectedMemory v) := by
  have pre : Retained v.mem (prefixMemory v) := by
    unfold prefixMemory
    exact store64 (store64 (store64 (store64 (store64 (store64 (Quic.TPWrite.ARM64.Access.keep _))))))
  have middle : Retained v.mem (throughCallMemory v) := by
    unfold throughCallMemory
    split
    · exact pre
    · exact store64 pre
  exact store64 middle

end Quic.MaybeKeyUpdate.ARM64
