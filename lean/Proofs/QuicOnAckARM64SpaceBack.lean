import Proofs.QuicOnAckARM64SpaceRun

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (written)
variable {slots : List (Nat × Address)} {k : SpaceID} {q : Request} {t : Arm64.State}

theorem spaceBack (act : Active a q s (callOffset k.call)) (e : Loaded l a)
    (fresh : ∀ d ∈ slots.map Prod.fst, 168+8 ≤ d ∨ d+8 ≤ 168) :
    let u := invoke a.b k.call s
    AtSpace a m slots k u → SpaceEvidence a k u t → Active a q t (callOffset k.call + 4) ∧
      Installed os.profile a.b m (bytes t.mem) ((168,k.offset) :: slots) ∧
      reg t 25 = reg s 25 := by
  intro u h done
  have g := e.geometry
  have addr : spaceOut os.profile a.b = cell os.profile a.b 168 := by
    cases os <;> rfl
  have wr := show writes os.profile a.b (spaceOut os.profile a.b) 8 from .inr g.spaceOutHit
  obtain ⟨frame,mem⟩ := store_at e h.frame (t := t) (w := k.offset)
    wr done.mem
  have pc : t.pc = a.b.entry + BitVec.ofNat 64 (callOffset k.call + 4) := done.pc
  rw [addr] at mem
  have bank := h.bank.drop.push (i := 168) (w := k.offset) g
      (by cases os <;> decide) (by decide) fresh mem
  have top : t.sp = a.b.fp os.profile := by
    rw [done.sp,h.sp,childSP,show os.profile.stack = 0 by cases os <;> rfl]
    simp
  have vec := congrArg Arm64.State.vregs done.ambient
  change t.vregs = u.vregs at vec
  refine ⟨⟨frame,pc,top,
    (done.keeps 27 (by decide) (by decide)).trans act.arena,
    (done.keeps 21 (by decide) (by decide)).trans act.ranges,
    (done.keeps 20 (by decide) (by decide)).trans act.space,
    (done.keeps 22 (by decide) (by decide)).trans act.count,
    (done.keeps 23 (by decide) (by decide)).trans act.delay,
    (done.keeps 19 (by decide) (by decide)).trans act.connection,
    done.live,vec.trans act.vectors,
    (done.keeps 18 (by decide) (by decide)).trans act.platform⟩,bank,done.keeps 25 (by decide) (by decide)⟩

end Quic.OnAck.ARM64
