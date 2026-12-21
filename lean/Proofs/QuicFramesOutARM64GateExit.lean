import Proofs.QuicFramesOutGateLocal
import Proofs.QuicFramesOutGateProtect
import Expected.QuicFramesOutARM64GateImage
import Proofs.QuicFramesOutARM64GateStores

namespace Quic.FramesOut.ARM64
variable {ctx : Registered.GateContext}
open Quic.Baseline Quic.FramesOut.Registered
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
variable {t : Arm64.State}

open Quic.StreamFree.Registered (wordAt)

structure AfterGate (a : Invocation os) (t : Arm64.State) (ctx : GateContext) : Prop where
  active : Active a t (callOffset (gateCall ctx.c) + 4) ctx.n
  bank : Installed os.profile a.b ctx.before (bytes t.mem) (dataSlots a)
  result : wordAt (bytes t.mem) (localPtr os.profile a.b 56) = decision ctx.gate ctx.c

theorem gateExit (e : Loaded l a) (act : Active a s (callOffset (gateCall ctx.c)) ctx.n) :
    let v := invoke a.b (gateCall ctx.c) s
    LiveGate a v ctx → GatePost a v t ctx →
    AfterGate a t ctx := by
  intro v h done
  have g := e.geometry
  obtain ⟨frame,bank⟩ := gateStores e h
  have fresh : ∀ d ∈ (dataSlots a).map Prod.fst,
      bodyStart os.profile + 64 ≤ d ∨ d+8 ≤ bodyStart os.profile + 56 := by
    cases os <;> simp [dataSlots,saved,bodyStart,Quic.HeapAlloc.ARM64.OS.profile]
  let u := {v with mem := MayElicit.ARM64Frame.afterRing v}
  have store : t.mem = u.mem.write64 (localPtr os.profile a.b 56) (decision ctx.gate ctx.c) := by
    rw [← h.arg4];exact done.memory
  obtain ⟨f,mem⟩ := store_at e (s := u) (t := t) frame g.outWrite store
  obtain ⟨kept,output⟩ := bank.drop.lastWord g fresh mem
  obtain ⟨live,sp,_,_,pc,abi⟩ := done.returned
  have top : t.sp = a.b.fp os.profile := by
    rw [sp,h.sp,childSP,show os.profile.stack = 0 by cases os <;> rfl];simp
  have vec : t.vregs = v.vregs := congrArg (fun st => st.vregs) (congrArg Prod.snd abi)
  have regs := congrArg Prod.fst abi
  simp only [MayElicit.ARM64Frame.abi,List.cons.injEq,and_true] at regs
  obtain ⟨r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28⟩ := regs
  exact ⟨⟨f,pc.trans h.returning,top,r27.trans act.arena,r23.trans act.packet,
    r19.trans act.connection,r21.trans act.cursor,r22.trans act.limit,r24.trans act.start,r25.trans act.report,
    r26.trans act.sprec,r20.trans act.space,live,vec.trans act.vectors,r18.trans act.platform⟩,kept,output⟩

end Quic.FramesOut.ARM64
