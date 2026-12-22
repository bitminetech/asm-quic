import Proofs.QuicExpandLabelX86Zone
import Expected.QuicExpandLabelX86Outer
import Proofs.QuicSendVNAlign

namespace Quic.ExpandLabel.X86_64
open Quic.HkdfExtract
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.ExpandLabel.Registered

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}

variable {dst : Val} {pc : Nat}

open Quic.SendVN (alignedPair)

def untouched (s : Cpu) (a : Val) :=
  ¬ within (spot s 856) 8 a ∧ ¬ within (spot s 1360) 16 a

def protectedByte (s : Cpu) (a : Val) :=
  free s a ∨ (s.regs.rsp.toNat-48 ≤ a.toNat ∧ a.toNat < s.regs.rsp.toNat+8)

structure Route (s : Cpu) (src dst : Val) (n : Nat) : Prop where
  bound : n ≤ 64
  source : src.toNat + n ≤ 2^64
  dest : dst.toNat + n ≤ 2^64
  apart : ∀ a, within dst n a → ¬ within src n a
  safe : ∀ a, within dst n a → ¬ protectedByte s a
  srcFree : ∀ a, within src n a → untouched s a
  dstFree : ∀ a, within dst n a → untouched s a

structure Armed (base : Val) (s t : Cpu) (src dst : Val) (n pc : Nat) : Prop where
  atSite : At base s t pc
  dest : t.regs.rdi = dst
  source : t.regs.rsi = src
  amount : t.regs.rdx = BitVec.ofNat 64 n

structure After (base : Val) (s t u : Cpu) (pc : Nat) : Prop where
  pcEq : u.rip = atByte base pc
  live : u.ms = none
  df : u.flags.df = false
  sp : u.regs.rsp = spot s 864
  context : u.regs.r13 = t.regs.r13
  stable : Stable s u.mem

structure Changed (m l : Mem) (src dst : Val) (n : Nat) : Prop where
  frame : ∀ a, ¬ within dst n a → l.read a = m.read a
  data : ∀ i < n, l.read (atByte dst i) = m.read (atByte src i)

structure Moved (base : Val) (s t u : Cpu) (src dst : Val) (n pc : Nat) : Prop where
  after : After base s t u pc
  endPtr : u.regs.rax = atByte dst n
  frame : ∀ a, untouched s a → ¬ within dst n a → u.mem.read a = t.mem.read a
  data : ∀ i < n, u.mem.read (atByte dst i) = t.mem.read (atByte src i)

theorem Changed.stable (d : Changed m l src dst n) (g : Route s src dst n)
    (f : Stable s m) : Stable s l :=
  fun p hp => (d.frame p fun hit => g.safe _ hit hp).trans (f p hp)

theorem Outer.trans {xs ys} (h : Outer base s xs t) (g : Outer base t ys u) :
    Outer base s (xs ++ ys) u := by
  induction h with
  | done => exact g
  | cons front _ ih => exact .cons front (ih g)

end Quic.ExpandLabel.X86_64
