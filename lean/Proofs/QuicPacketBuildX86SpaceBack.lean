import Proofs.QuicPacketBuildX86SpaceRun

namespace Quic.PacketBuild.X86_64
open X86
open Quic.Baseline Quic.PacketBuild.Registered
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
variable {k : SpaceID} {n : Address} {t : Cpu}

theorem spaceBack (act : Active a s (callOffset k.call) n) (e : Loaded l a) :
    let u := invoke a.b k.call s
    AtSpace a m k u → SpaceEvidence a k u t → Active a t (callOffset k.call + 5) n ∧
      Installed os.profile a.b m (bytes t.mem) ((88,k.offset) :: dataSlots a) := by
  intro u h done
  have g := e.geometry
  have addr : spaceOut os.profile a.b = cell os.profile a.b 88 := by
    cases os <;> rfl
  have wr := show writes os.profile a.b (spaceOut os.profile a.b) 8 from .inr (.inr (.inr (g.spaceOutHit)))
  obtain ⟨frame,mem⟩ := store_at e h.frame (t := t) (w := k.offset)
    wr done.mem
  have pc : t.rip = a.b.entry + BitVec.ofNat 64 (callOffset k.call + 5) := done.pc
  rw [addr] at mem
  have bank := h.bank.drop.push (i := 88) (w := k.offset) g
      (by cases os <;> decide) (by decide) (by simp [dataSlots,saved]) mem
  have top : t.regs.rsp = a.b.fp os.profile := by
    rw [done.sp,h.sp,childSP,show os.profile.stack = 8 by cases os <;> rfl]
    simp
    exact BitVec.sub_add_cancel _ _
  have kept := done.keeps
  have env := done.ambient
  simp only [Space.X86_64.nonvolatile,Prod.mk.injEq] at kept
  simp only [Space.X86_64.ambient,Prod.mk.injEq] at env
  obtain ⟨bx,bp,cursor,limit,packet,arena⟩ := kept
  obtain ⟨fs,gs,xmm,mxcsr,mmx,df⟩ := env
  refine ⟨⟨frame,pc,top,arena.trans act.arena,packet.trans act.packet,bp.trans act.space,
    bx.trans act.connection,cursor.trans act.cursor,limit.trans act.output,done.live,df.trans act.direction,?_⟩,bank⟩
  rw [← act.ambient]
  change Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient u
  unfold Quic.HeapFree.X86_64.ambient
  rw [df,fs,gs,xmm,mxcsr,mmx]

end Quic.PacketBuild.X86_64
