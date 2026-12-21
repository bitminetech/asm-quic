import Proofs.QuicOnAckARM64RecordRun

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
variable {slots : List (Nat × Address)} {k : Pass} {i : Address} {q : Request} {t : Arm64.State}

theorem recordBack (act : Active a q s (callOffset k.call)) (e : Loaded l a)
    (fresh : ∀ d ∈ slots.map Prod.fst, 152+8 ≤ d ∨ d+8 ≤ 152) :
    let u := invoke a.b k.call s
    AtRecord a m slots k i u → RecordEvidence a k (recordInput a.b m i).word u t → Active a q t (callOffset k.call + 4) ∧
      Installed os.profile a.b m (bytes t.mem) ((152,(recordInput a.b m i).word) :: slots) ∧
      reg t 24 = reg s 24 ∧ reg t 25 = reg s 25 ∧ reg t 26 = reg s 26 := by
  intro u h done
  have g := e.geometry
  have addr : recordOut os.profile a.b = cell os.profile a.b 152 := by
    cases os <;> rfl
  have wr := show writes os.profile a.b (recordOut os.profile a.b) 8 from .inr g.recordOutHit
  obtain ⟨frame,mem⟩ := store_at e h.frame (t := t) (w := (recordInput a.b m i).word)
    wr done.mem
  have pc : t.pc = a.b.entry + BitVec.ofNat 64 (callOffset k.call + 4) := done.pc
  rw [addr] at mem
  have bank := h.bank.drop.push (i := 152) (w := (recordInput a.b m i).word) g
      (by cases os <;> decide) (by decide) fresh mem
  have top : t.sp = a.b.fp os.profile := by
    rw [done.sp,h.sp,childSP,show os.profile.stack = 0 by cases os <;> rfl]
    simp
  have vec := congrArg Arm64.State.vregs done.ambient
  change t.vregs = u.vregs at vec
  refine ⟨⟨frame,pc,top,
    (done.keeps 27 (by decide) (by decide) (by decide)).trans act.arena,
    (done.keeps 21 (by decide) (by decide) (by decide)).trans act.ranges,
    (done.keeps 20 (by decide) (by decide) (by decide)).trans act.space,
    (done.keeps 22 (by decide) (by decide) (by decide)).trans act.count,
    (done.keeps 23 (by decide) (by decide) (by decide)).trans act.delay,
    (done.keeps 19 (by decide) (by decide) (by decide)).trans act.connection,
    done.live,vec.trans act.vectors,
    (done.keeps 18 (by decide) (by decide) (by decide)).trans act.platform⟩,bank,
    done.keeps 24 (by decide) (by decide) (by decide),
    done.keeps 25 (by decide) (by decide) (by decide),
    done.keeps 26 (by decide) (by decide) (by decide)⟩

end Quic.OnAck.ARM64
