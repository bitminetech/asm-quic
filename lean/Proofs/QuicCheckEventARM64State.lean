import Proofs.QuicCheckEventARM64Blocks

namespace Quic.CheckEvent.ARM64
open Arm64
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {os : OS} {s t u : State} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.ARM64 (MemoryFrame)
open Quic.Lookup.ARM64 (header reg)


abbrev field (c : Call os) (i : Nat) := fields (model os) c i

structure Live (c : Call os) (s : State) : Prop where
  kept : Kept c s
  running : s.status = .Running
  sp : s.sp = c.d.a.sp-16
  vec : s.vregs = c.s.vregs
  saved : ∀ i : BitVec 5, 18 ≤ i.toNat → i.toNat < 29 → s.regs.read i = c.s.regs.read i
  fp : s.mem.read64 (c.d.a.sp-16) = reg c.s 29
  lr : s.mem.read64 (c.d.a.sp-8) = c.d.a.ret
  event : reg s 0 = c.d.a.event
  room : reg s 1 = c.d.a.room
  output : reg s 2 = c.d.a.output

def spot : Point → Nat
  | (.test .room) => 8
  | (.test .size) => 20
  | (.test .aligned) => 32
  | (.test .fits) => 40
  | (.test .k1) => 48
  | (.test .k2) => 60
  | (.test .k3) => 68
  | (.test .k4) => 76
  | (.test .k5) => 84
  | (.test .k6) => 92
  | (.test .k7) => 100
  | (.last .unknown) => 108
  | (.test .datagram) => 112
  | (.test .count) => 120
  | (.test .payload) => 136
  | (.last .addr24) => 148
  | (.test .dial) => 164
  | (.test .peer) => 172
  | (.last .addr32) => 184
  | (.test .openSize) => 200
  | (.last .opened) => 208
  | (.test .write) => 212
  | (.test .length) => 220
  | (.last .written) => 236
  | (.test .closeSize) => 240
  | (.last .closed) => 248
  | (.test .code) => 252
  | (.test .badCode) => 260
  | (.last .good) => 272
  | (.last .bad) => 280

def Fact (c : Call os) (s : State) : Point → Prop
  | (.test .size) => 16 ≤ c.d.a.count ∧ reg s 3 = num c.d.a.count
  | (.test .aligned) => 16 ≤ c.d.a.count ∧ reg s 3 = num c.d.a.count ∧ reg s 4 = field c 0
  | (.test .fits) => 16 ≤ c.d.a.count ∧ reg s 3 = num c.d.a.count ∧ reg s 4 = field c 0
  | (.test .k1) => 16 ≤ c.d.a.count ∧ (field c 0).toNat ≤ c.d.a.count ∧ reg s 4 = field c 0
  | (.test .k2) => (field c 0).toNat ≤ c.d.a.count ∧ reg s 4 = field c 0 ∧ reg s 5 = field c 8
  | (.test .k3) => (field c 0).toNat ≤ c.d.a.count ∧ reg s 4 = field c 0 ∧ reg s 5 = field c 8
  | (.test .k4) => (field c 0).toNat ≤ c.d.a.count ∧ reg s 4 = field c 0 ∧ reg s 5 = field c 8
  | (.test .k5) => (field c 0).toNat ≤ c.d.a.count ∧ reg s 4 = field c 0 ∧ reg s 5 = field c 8
  | (.test .k6) => (field c 0).toNat ≤ c.d.a.count ∧ reg s 4 = field c 0 ∧ reg s 5 = field c 8
  | (.test .k7) => (field c 0).toNat ≤ c.d.a.count ∧ reg s 4 = field c 0 ∧ reg s 5 = field c 8
  | (.test .datagram) => (field c 0).toNat ≤ c.d.a.count ∧ reg s 4 = field c 0
  | (.test .count) => (field c 0).toNat ≤ c.d.a.count ∧ 64 ≤ (field c 0).toNat ∧ reg s 4 = field c 0
  | (.test .payload) => (field c 0).toNat ≤ c.d.a.count ∧ 64 ≤ (field c 0).toNat ∧ reg s 4 = field c 0 ∧ reg s 5 = field c 56 ∧ (field c 56).toNat < 65536
  | (.last .addr24) => 64 ≤ c.d.a.count
  | (.test .dial) => (field c 0).toNat ≤ c.d.a.count ∧ reg s 4 = field c 0
  | (.test .peer) => 120 ≤ c.d.a.count
  | (.last .addr32) => 120 ≤ c.d.a.count
  | (.test .openSize) => (field c 0).toNat ≤ c.d.a.count ∧ reg s 4 = field c 0
  | (.test .write) => (field c 0).toNat ≤ c.d.a.count ∧ reg s 4 = field c 0
  | (.test .length) => (field c 0).toNat ≤ c.d.a.count ∧ 32 ≤ (field c 0).toNat ∧ reg s 4 = field c 0
  | (.test .closeSize) => (field c 0).toNat ≤ c.d.a.count ∧ reg s 4 = field c 0
  | (.test .code) => (field c 0).toNat ≤ c.d.a.count ∧ reg s 4 = field c 0
  | (.test .badCode) => 32 ≤ c.d.a.count
  | _ => True

structure At (c : Call os) (q : Point) (s : State) : Prop extends Live c s where
  pc : s.pc = atByte c.d.a.entry (spot q)
  fact : Fact c s q

end Quic.CheckEvent.ARM64
