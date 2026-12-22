import Proofs.QuicDeriveKeysX86Setup
namespace Quic.DeriveKeys.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.DeriveKeys.Registered
open Quic.MessageHash (offset)
open Quic.HkdfExtract (atByte within)
open Quic.ExpandLabel.X86_64 (OS)
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {base : Val} {s t u v : Cpu} {a : Val} {os : OS} {k : Part} {done : List UInt8}

open Quic.ExpandLabel (collect)

theorem zeros (m : Mem) (a : Val) :
    collect (m.writeSize .d a 0).read a 4 = [0,0,0,0] := by
  have byte (i : Nat) (hi : i < 4) :
      UInt8.ofBitVec ((m.writeSize .d a 0).read (atByte a i)) = 0 := by
    change UInt8.ofBitVec ((m.writeN a 0 4).read (a + BitVec.ofNat 64 i)) = 0
    rw [read_written_byte _ _ _ _ _ hi (by decide)]
    simp
  change [UInt8.ofBitVec ((m.writeSize .d a 0).read (atByte a 0)),
    UInt8.ofBitVec ((m.writeSize .d a 0).read (atByte a 1)),
    UInt8.ofBitVec ((m.writeSize .d a 0).read (atByte a 2)),
    UInt8.ofBitVec ((m.writeSize .d a 0).read (atByte a 3))] = _
  rw [byte 0 (by decide),byte 1 (by decide),byte 2 (by decide),byte 3 (by decide)]

def padLog (base dst : Val) : List Event := [⟨base+90,7,[(.write,dst+28,4)]⟩]

theorem padPath (e : Entry base s) (h : Returned base s t .iv done) (len : done.length = 28) :
    Path base t (padLog base s.regs.rsi) (op90 t) ∧
    Resident base s (op90 t) (done ++ [0,0,0,0]) ∧ Held s (op90 t) ∧ (op90 t).rip = base+97 := by
  have pc : t.rip = base+90 := h.pc
  have step := single90 (s:=t) (h.image e (by omega)) pc h.live
  rw [h.dst] at step
  have pad : Padded (pointers base s) t.mem.read (op90 t).mem.read := by
    simp only [Padded,pointers,op90,h.dst]
    refine ⟨zeros _ _,?_⟩
    intro a ha
    have fit : s.regs.rsi.toNat + 48 ≤ 2^64 := e.inputs.output.bound
    have bound : (atByte s.regs.rsi 28).toNat + 4 ≤ 2^64 := by
      rw [pos fit (by decide)]
      omega
    apply writeN_outside
    intro i hi eq
    apply ha
    rw [eq]
    exact Quic.HkdfExtract.inside bound hi
  refine ⟨step,⟨h.live,h.df,preserved e h.stack ?_,h.progress.pad e.inputs len pad⟩,
    ⟨h.src,h.dst⟩,?_⟩
  · intro a _ far
    apply pad.2
    change ¬within (atByte s.regs.rsi 28) 4 a
    have fit : s.regs.rsi.toNat + 48 ≤ 2^64 := e.inputs.output.bound
    unfold within at *
    rw [pos fit (by decide)]
    omega
  · change t.rip+7 = _
    rw [pc,BitVec.add_assoc];rfl

end Quic.DeriveKeys.X86_64
