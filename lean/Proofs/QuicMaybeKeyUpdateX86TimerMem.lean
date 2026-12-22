import Proofs.QuicMaybeKeyUpdateX86TimerEntry
import Proofs.QuicMaybeKeyUpdateX86TimerRun

namespace Quic.MaybeKeyUpdate.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.MaybeKeyUpdate.Registered
open Quic.MessageHash (offset)
open Quic.HkdfExtract (within atByte inside)
open Quic.KeyUpdate (Outside Framed Covers writable)
open Quic.NextRxKeys.X86_64 (wordRead writeAwayPart)
open Quic.ExpandLabel.X86_64 (OS)

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {base : Val} {s t u : Cpu} {a : Val} {os : OS} {v x y : Cpu}


open Quic.PhaseStart.X86_64 (stackBase prefixStores preparedMemory throughCallMemory expectedMemory
  nextPN snapshot ptoInputs Runs)
open Quic.CrxTouches.Registered (read64)

theorem Called.away (c : Called base s u v) (e : Start base s) {i : Nat} (hi : i+8 ≤ 56)
    {x : Val} (far : ¬within (bottom s) 1864 x) (m : Mem) (z : Val) :
    (m.writeSize .q (atByte (stackBase v) i) z).read x = m.read x := by
  have pos := Quic.DeriveKeys.pos (c.valid e) (i:=i) (by omega)
  have := c.valid e
  apply writeAwayPart _ _ _ (by omega)
  intro w
  apply far
  apply c.cover e
  unfold within at *
  omega

theorem Called.awayZero (c : Called base s u v) (e : Start base s)
    {x : Val} (far : ¬within (bottom s) 1864 x) (m : Mem) (z : Val) :
    (m.writeSize .q (stackBase v) z).read x = m.read x := by
  have := c.valid e
  apply writeAwayPart _ _ _ (by omega)
  exact fun w => far (c.cover e _ (widen (by decide) w))

def savedFirst (v : Cpu) :=
  let f := stackBase v
  let m := ((v.mem.writeSize .q (f+8) v.regs.rdi).writeSize .q (f+16) v.regs.rsi).writeSize .q (f+24) 2
  m.writeSize .q (v.regs.rdi+2024) (nextPN v)

theorem Called.kept (c : Called base s u v) (e : Start base s)
    {x : Val} (far : ¬within (bottom s) 1864 x) :
    (throughCallMemory (timerPC base) v).read x = (savedFirst v).read x := by
  have same : (preparedMemory (timerPC base) v).read x = (savedFirst v).read x :=
    c.awayZero e far (savedFirst v) (Quic.PhaseStart.X86_64.continuation (timerPC base))
  unfold throughCallMemory
  split
  · exact (c.away e (i:=32) (by decide) far _ _).trans same
  · exact same

theorem Called.first (c : Called base s u v) (e : Start base s) :
    (throughCallMemory (timerPC base) v).readSize .q (v.regs.rdi+2024) = nextPN v := by
  refine Eq.trans (b:= (savedFirst v).readSize .q (v.regs.rdi+2024)) ?_ (read_write_word _ _ _)
  apply read_word_unchanged
  intro i hi
  apply c.kept e
  rw [c.conn]
  exact fun w => (e.layout.part (i:=2024) (k:=8) (by decide) (by decide)).away hi (widen (by decide) w)

theorem Called.body (c : Called base s u v) (e : Start base s)
    {x : Val} (far : ¬within (bottom s) 1864 x) (off : ¬within (s.regs.rbx+2024) 8 x) :
    (throughCallMemory (timerPC base) v).read x = v.mem.read x := by
  rw [c.kept e far]
  unfold savedFirst
  dsimp only
  have fit : (v.regs.rdi+2024).toNat+8 ≤ 2^64 := by
    rw [c.conn]
    exact (e.layout.part (i:=2024) (k:=8) (by decide) (by decide)).bound
  have no : ¬within (v.regs.rdi+2024) 8 x := by rw [c.conn];exact off
  rw [writeAwayPart _ _ _ fit _ no]
  exact (c.away e (i:=24) (by decide) far _ _).trans
    ((c.away e (i:=16) (by decide) far _ _).trans (c.away e (i:=8) (by decide) far _ _))

end Quic.MaybeKeyUpdate.X86_64
