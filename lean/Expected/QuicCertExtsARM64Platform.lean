import Expected.QuicCertExtsARM64Engine
import Expected.QuicCertExtsLayout
import Expected.QuicCertExtsARM64Children

namespace Quic.CertExts.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.CertExts.Registered

structure Invocation (os : OS) where
  initial : State
  caller : Load os.profile
  callee : Calls os.profile
  b : Buffers
  input : Input

structure Text {os : OS} (a : Invocation os) (m : Memory) : Prop where
  prefixCode : ∀ i : Fin Quic.DerNext.ARM64.prefixWords.length,
    let pc := Quic.DerNext.ARM64.site a.b.derEntry i.val
    pc.toNat % 4 = 0 ∧ m.canExec pc 4 = true ∧ m.read32 pc = Quic.DerNext.ARM64.prefixWords[i.val]
  parser : Quic.DerNext.ARM64.HasImage (a.b.derEntry + 8) m
  policy : Quic.ExtUnderstood.ARM64.HasImage a.b.policyEntry m
  wrapper : HasImage a.b.entry m
  linked : readsImage m.read8 a.b.entry (fetchImage os.profile)

structure Loaded {os : OS} (load : Load os.profile) (a : Invocation os) : Prop where
  caller : a.caller = load
  link : Resolved load a.callee a.b
  geometry : Geometry os.profile a.b
  source : Source a.b (bytes a.initial.mem) a.input
  pc : a.initial.pc = a.b.entry
  live : a.initial.status = .Running
  stack : a.initial.sp = a.b.sp
  returning : reg a.initial 30 = a.b.ret
  base : reg a.initial 0 = a.b.base
  output : reg a.initial 2 = a.b.output
  span : reg a.initial 1 = a.b.span
  incoming : callerBinding load a.b a.initial.mem.read8
    (fun v n => a.initial.mem.canExec v n = true)
  text : ∀ m : Memory, Immutable os.profile a.b m.read8 a.initial.mem.read8 →
    (∀ v, m.perm v = a.initial.mem.perm v) → Text a m
  executable : ∀ r ∈ a.b.images os.profile, ∀ v n, inside r v n →
    a.initial.mem.canExec v n = true
  readable : ∀ v n, inside a.b.input v n ∨ inside a.b.window v n ∨
    inside (a.b.stack os.profile) v n → a.initial.mem.canRead v n = true
  writable : ∀ v n, inside a.b.answer v n ∨
    inside (a.b.scratch os.profile) v n → a.initial.mem.canWrite v n = true

end Quic.CertExts.ARM64
