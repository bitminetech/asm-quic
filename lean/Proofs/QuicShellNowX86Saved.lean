import Proofs.QuicShellNowX86Head

namespace Quic.ShellNow.X86_64
open Quic.Baseline
open Quic.Winsock (plus reads)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.Put24.Contract (Load)
open Quic.Winsock.X86_64 (CoreKeep ABI)
open X86

set_option maxRecDepth 32000
set_option maxHeartbeats 4500000

variable {l : Load .windowsX86} {p : Key} {s t u : Cpu} {es : List Event}


theorem buffer_nat (q : Query) (g : Geometry .x86 p) :
    (buffer q p).toNat = (p.frame .x86).toNat + (if q = .counter then 32 else 40) := by
  have lo := g.low
  have fn := g.frame_nat
  have bound := p.sp.isLt
  simp only [frameSize] at lo fn
  cases q
  · change (p.frame .x86 + 32).toNat = (p.frame .x86).toNat + 32
    rw [BitVec.toNat_add,Nat.mod_eq_of_lt]
    · rfl
    · change (p.frame .x86).toNat + 32 < 2^64
      omega
  · change (p.frame .x86 + 40).toNat = (p.frame .x86).toNat + 40
    rw [BitVec.toNat_add,Nat.mod_eq_of_lt]
    · rfl
    · change (p.frame .x86).toNat + 40 < 2^64
      omega

theorem untouched {q : Query} {c : Address} (reply : Reply q p u c t)
    (g : Geometry .x86 p) (loc : Address) (fit : inside (p.stack .x86) loc 8)
    (gap : (buffer q p).toNat + 8 ≤ loc.toNat ∨
      (p.frame .x86).toNat + 32 ≤ loc.toNat ∧ loc.toNat + 8 ≤ (buffer q p).toNat) :
    t.mem.readSize .q loc = u.mem.readSize .q loc := by
  have scope : MemoryFrame (area q p) u.mem t.mem :=
    reply.outside
  apply MemoryFrame.read64 scope
  intro i hi h
  have valid : (Region.mk loc 8).Valid := by
    have ub := fit.2
    have lim := g.stackValid
    unfold Region.Valid at *
    simp only
    omega
  have eq : (loc + BitVec.ofNat 64 i).toNat = loc.toNat + i :=
    offset_nat valid (d := i) (w := 1) hi (by decide)
  have bn := buffer_nat q g
  rcases h.2 with low | ⟨lb,ub⟩
  · split at bn <;> omega
  · simp only at lb ub
    omega

theorem ticksHeld (g : Geometry .x86 p) {c : Address}
    (reply : Reply .frequency p u c t) :
    t.mem.readSize .q (buffer .counter p) = u.mem.readSize .q (buffer .counter p) := by
  refine untouched reply g _ (bufferRoom _ g) (.inr ?_)
  rw [buffer_nat _ g,buffer_nat _ g]
  simp

theorem callPreserves (v : Cpu) :
    (frequencyEntry v).mem.readSize .q (v.regs.rsp+32) =
    v.mem.readSize .q (v.regs.rsp+32) := by
  let loc := v.regs.rsp-8
  have scope : MemoryFrame (fun a => ∃ j : Nat, j < 8 ∧ a = loc + BitVec.ofNat 64 j)
      v.mem (frequencyEntry v).mem :=
    MemoryFrame.word v.mem loc (v.rip+5+5) fun j h => ⟨j,h,rfl⟩
  apply MemoryFrame.read64 scope
  rintro i hi ⟨j,hj,eq⟩
  unfold loc at eq
  bv_omega

end Quic.ShellNow.X86_64
