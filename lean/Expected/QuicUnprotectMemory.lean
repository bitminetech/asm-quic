import Expected.QuicHpCoreMemory
import Reference.QuicUnprotect

namespace Quic.Unprotect
open Quic.HkdfExtract (Addr within atByte)
open Quic.ExpandLabel (Reader Span)

structure Args where
  keys : Addr
  buf : Addr
  pn : Addr
  total : Addr
  work : Addr

def Args.hp (p : Args) : Quic.HpCore.Args := ⟨p.keys+32,p.work+3368,p.work+3384⟩
def Args.window (p : Args) := p.buf+p.pn
def Args.source (p : Args) := p.window+4
def Args.fits (p : Args) := p.pn.toNat + 20 ≤ p.total.toNat
def Args.packet (p : Args) (m : Reader) : PacketBytes :=
  fun i => UInt8.ofBitVec (m (atByte p.buf i))
def Args.expected (p : Args) (m : Reader) :=
  result (Quic.HpCore.read16 m p.hp.key) (p.packet m) p.pn.toNat p.total.toNat

def writable (p : Args) (a : Addr) :=
  within p.buf p.total.toNat a ∨ within p.hp.sample 32 a

structure Buffers (lo : Addr) (n : Nat) (p : Args) : Prop where
  key : Span lo n p.keys 48
  packet : Span lo n p.buf p.total.toNat
  work : Span lo n p.work 3400
  keyAligned : p.keys.toNat % 8 = 0
  workAligned : p.work.toNat % 8 = 0
  keyFree : ∀ a, within p.keys 48 a → ¬within p.buf p.total.toNat a ∧ ¬within p.work 3400 a
  packetFree : ∀ a, within p.buf p.total.toNat a → ¬within p.work 3400 a

structure Post (lo : Addr) (n : Nat) (p : Args) (m t : Reader) (status : Addr) : Prop where
  code : status = BitVec.ofNat 64 (p.expected m).1
  packet : ∀ i < p.total.toNat, p.packet t i = (p.expected m).2 i
  frame : ∀ a, ¬within lo n a → ¬writable p a → t a = m a
  rollback : status ≠ 0 → ∀ a, ¬within lo n a → t a = m a

end Quic.Unprotect
