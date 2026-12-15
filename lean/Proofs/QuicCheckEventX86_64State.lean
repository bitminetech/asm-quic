import Proofs.QuicCheckEventX86_64Blocks

namespace Quic.CheckEvent.X86_64
open X86
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {os : OS} {s t u : Cpu} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.X86_64 (MemoryFrame)
open Quic.Lookup.X86_64 (header)


abbrev field (c : Call os) (i : Nat) := fields (model os) c i

structure Live (c : Call os) (s : Cpu) : Prop where
  kept : Kept c s
  running : s.ms = none
  sp : s.regs.rsp = c.d.a.sp-8
  amb : HeapFree.X86_64.ambient s = HeapFree.X86_64.ambient c.s
  saved : ∀ r, HeapAlloc.X86_64.preserved r → s.regs.get r = c.s.regs.get r
  direction : s.flags.df = false
  event : s.regs.rdi = c.d.a.event
  room : s.regs.rsi = c.d.a.room
  output : s.regs.rdx = c.d.a.output

def spot : Point → Nat
  | (.test .room) => 4
  | (.test .size) => 17
  | (.test .aligned) => 30
  | (.test .fits) => 43
  | (.test .k1) => 52
  | (.test .k2) => 62
  | (.test .k3) => 68
  | (.test .k4) => 74
  | (.test .k5) => 80
  | (.test .k6) => 86
  | (.test .k7) => 92
  | (.last .unknown) => 98
  | (.test .datagram) => 103
  | (.test .count) => 109
  | (.test .payload) => 121
  | (.last .addr24) => 130
  | (.test .dial) => 144
  | (.test .peer) => 150
  | (.last .addr32) => 160
  | (.test .openSize) => 174
  | (.last .opened) => 180
  | (.test .write) => 182
  | (.test .length) => 188
  | (.last .written) => 201
  | (.test .closeSize) => 203
  | (.last .closed) => 209
  | (.test .code) => 211
  | (.test .badCode) => 217
  | (.last .good) => 227
  | (.last .bad) => 234

def Fact (c : Call os) (s : Cpu) : Point → Prop
  | (.test .size) => 16 ≤ c.d.a.count ∧ s.regs.rcx = num c.d.a.count
  | (.test .aligned) => 16 ≤ c.d.a.count ∧ s.regs.rcx = num c.d.a.count ∧ s.regs.r8 = field c 0
  | (.test .fits) => 16 ≤ c.d.a.count ∧ s.regs.rcx = num c.d.a.count ∧ s.regs.r8 = field c 0
  | (.test .k1) => 16 ≤ c.d.a.count ∧ (field c 0).toNat ≤ c.d.a.count ∧ s.regs.r8 = field c 0
  | (.test .k2) => (field c 0).toNat ≤ c.d.a.count ∧ s.regs.r8 = field c 0 ∧ s.regs.rax = field c 8
  | (.test .k3) => (field c 0).toNat ≤ c.d.a.count ∧ s.regs.r8 = field c 0 ∧ s.regs.rax = field c 8
  | (.test .k4) => (field c 0).toNat ≤ c.d.a.count ∧ s.regs.r8 = field c 0 ∧ s.regs.rax = field c 8
  | (.test .k5) => (field c 0).toNat ≤ c.d.a.count ∧ s.regs.r8 = field c 0 ∧ s.regs.rax = field c 8
  | (.test .k6) => (field c 0).toNat ≤ c.d.a.count ∧ s.regs.r8 = field c 0 ∧ s.regs.rax = field c 8
  | (.test .k7) => (field c 0).toNat ≤ c.d.a.count ∧ s.regs.r8 = field c 0 ∧ s.regs.rax = field c 8
  | (.test .datagram) => (field c 0).toNat ≤ c.d.a.count ∧ s.regs.r8 = field c 0
  | (.test .count) => (field c 0).toNat ≤ c.d.a.count ∧ 64 ≤ (field c 0).toNat ∧ s.regs.r8 = field c 0
  | (.test .payload) => (field c 0).toNat ≤ c.d.a.count ∧ 64 ≤ (field c 0).toNat ∧ s.regs.r8 = field c 0 ∧ s.regs.rax = field c 56 ∧ (field c 56).toNat < 65536
  | (.last .addr24) => 64 ≤ c.d.a.count
  | (.test .dial) => (field c 0).toNat ≤ c.d.a.count ∧ s.regs.r8 = field c 0
  | (.test .peer) => 120 ≤ c.d.a.count
  | (.last .addr32) => 120 ≤ c.d.a.count
  | (.test .openSize) => (field c 0).toNat ≤ c.d.a.count ∧ s.regs.r8 = field c 0
  | (.test .write) => (field c 0).toNat ≤ c.d.a.count ∧ s.regs.r8 = field c 0
  | (.test .length) => (field c 0).toNat ≤ c.d.a.count ∧ 32 ≤ (field c 0).toNat ∧ s.regs.r8 = field c 0
  | (.test .closeSize) => (field c 0).toNat ≤ c.d.a.count ∧ s.regs.r8 = field c 0
  | (.test .code) => (field c 0).toNat ≤ c.d.a.count ∧ s.regs.r8 = field c 0
  | (.test .badCode) => 32 ≤ c.d.a.count
  | _ => True

structure At (c : Call os) (q : Point) (s : Cpu) : Prop extends Live c s where
  pc : s.rip = atByte c.d.a.entry (spot q)
  fact : Fact c s q

end Quic.CheckEvent.X86_64
