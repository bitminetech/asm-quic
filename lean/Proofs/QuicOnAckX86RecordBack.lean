import Proofs.QuicOnAckX86RecordRun

namespace Quic.OnAck.X86_64
open X86
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (written)
variable {slots : List (Nat × Address)} {k : Pass} {i : Address} {q : Request} {t : Cpu}

theorem recordBack (act : Active a q s (callOffset k.call)) (e : Loaded l a)
    (fresh : ∀ d ∈ slots.map Prod.fst, 88+8 ≤ d ∨ d+8 ≤ 88) :
    let u := invoke a.b k.call s
    AtRecord a m slots k i u → RecordEvidence a k (recordInput a.b m i).word u t → Active a q t (callOffset k.call + 5) ∧
      Installed os.profile a.b m (bytes t.mem) ((88,(recordInput a.b m i).word) :: slots) := by
  intro u h done
  have g := e.geometry
  have addr : recordOut os.profile a.b = cell os.profile a.b 88 := by
    cases os <;> rfl
  have wr := show writes os.profile a.b (recordOut os.profile a.b) 8 from .inr g.recordOutHit
  obtain ⟨frame,mem⟩ := store_at e h.frame (t := t) (w := (recordInput a.b m i).word)
    wr done.mem
  have pc : t.rip = a.b.entry + BitVec.ofNat 64 (callOffset k.call + 5) := done.pc
  rw [addr] at mem
  have bank := h.bank.drop.push (i := 88) (w := (recordInput a.b m i).word) g
      (by cases os <;> decide) (by decide) fresh mem
  have top : t.regs.rsp = a.b.fp os.profile := by
    rw [done.sp,h.sp,childSP,show os.profile.stack = 8 by cases os <;> rfl]
    simp
    exact BitVec.sub_add_cancel _ _
  have kept := done.keeps
  have env := done.ambient
  simp only [RecordAt.X86_64.nonvolatile,Prod.mk.injEq] at kept
  simp only [RecordAt.X86_64.ambient,Prod.mk.injEq] at env
  obtain ⟨bx,bp,cursor,limit,packet,arena⟩ := kept
  obtain ⟨fs,gs,xmm,mxcsr,mmx,df⟩ := env
  refine ⟨⟨frame,pc,top,arena.trans act.arena,cursor.trans act.ranges,bp.trans act.space,
    limit.trans act.count,bx.trans act.connection,done.live,df.trans act.direction,?_⟩,bank⟩
  rw [← act.ambient]
  change Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient u
  unfold Quic.HeapFree.X86_64.ambient
  rw [df,fs,gs,xmm,mxcsr,mmx]

end Quic.OnAck.X86_64
