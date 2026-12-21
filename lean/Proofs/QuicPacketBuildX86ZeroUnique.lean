import Expected.QuicPacketBuildX86ZeroCall

namespace Quic.PacketBuild.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.PacketBuild.Registered

set_option maxHeartbeats 1200000
set_option maxRecDepth 18000

theorem zeroPC (i : Instr) (s : Cpu) :
    (Quic.Zero.X86_64.observation i s).fetch.address = s.rip := by
  unfold Quic.Zero.X86_64.observation
  dsimp only; split <;> first | rfl | split <;> rfl

theorem zeroUnique {os : OS} {a : Invocation os} {s t u : Cpu}
    (x : zeroRun a s u) (y : zeroRun a s t) : u = t := by
  obtain ⟨xs, x, before, hu⟩ := x
  obtain ⟨ys, y, prior, ht⟩ := y
  induction x generalizing ys t with
  | stop =>
    cases y with
    | stop => rfl
    | next => exact False.elim (prior _ List.mem_cons_self ((zeroPC _ _).trans hu))
  | next _ fetch _ ih =>
    cases y with
    | stop => exact False.elim (before _ List.mem_cons_self ((zeroPC _ _).trans ht))
    | next _ alt tail =>
      cases Option.some.inj (fetch.symm.trans alt)
      apply ih <;> first
        | assumption
        | exact tail
        | exact fun e h => before e (.tail _ h)
        | exact fun e h => prior e (.tail _ h)

end Quic.PacketBuild.X86_64
