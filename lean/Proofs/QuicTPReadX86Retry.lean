import Proofs.QuicTPReadX86RetrySites
import Proofs.QuicTPReadRetryFlag

namespace Quic.TPRead.X86_64
open X86
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.Vget (relativeAddress)
open Quic.TPWrite.X86_64 (byteRead)
variable {t : Cpu}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}

open Quic.HeapAlloc (readLE)

def retryFlagLog (b : Buffers) : List Event :=
  [⟨b.entry+1178,8,[(.read,b.connection+72,8)]⟩,
   ⟨b.entry+1186,6,[]⟩]

theorem retryFlagScope (e : Loaded l a) : Scoped os.profile a.b (retryFlagLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1178)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+72,8))
      (show reads os.profile a.b (a.b.connection+72) 8 from
        .inl (g.connectionRead (d := 72) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 1186)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem retryFlagCheck (e : Loaded l a) (c : Children Cpu)
    (h : MarkedAt a s 1178 cur wire q key)
    (args : Payload a s cur id n) :
    ∃ t, Route engine os.profile a.b c ((retryFlagLog a.b).map Observation.step) s t ∧
      MarkedAt a t (if (context (view (bytes a.initial.mem) a.b.connection)).retried = false then 1441 else 1192) cur wire q key ∧
      Payload a t cur id n := by
  have p0 := h.pc
  have r0 := retryOpStep0 e h.frame h.live h.pc
  let u := retryOp0 s
  have pc : u.rip = a.b.entry + 1186 := by
    change s.rip + 8 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := retryOpStep1 (s := u) e (h.frame.sameMem rfl) h.live pc
  have path : Path engine os.profile a.b (retryFlagLog a.b) s (retryOp1 u) := by
    have steps := r0.append r1
    simpa [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,p0,pc,h.conn,retryFlagLog] using steps
  have flag : Cc.e.eval u.flags = decide ((context (view (bytes a.initial.mem) a.b.connection)).retried = false) := by
    change Cc.e.eval (Flags.logic .q (s.mem.readSize .q (s.regs.rbx+72) &&& 2048) s.undefBit.1 s.flags) = _
    rw [h.conn,read_word _ _ (show (a.b.connection+72).toNat+8 ≤ 2^64 from
      e.geometry.connectionFit (d := 72) (by decide)),show wordAt (bytes s.mem) (a.b.connection+72) = BitVec.ofNat 64 (readLE (view (bytes a.initial.mem) a.b.connection) 72 8) from h.mem.connectionWord e.geometry (d := 72) (by decide)]
    apply Bool.eq_iff_iff.mpr
    simp [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc_q]
    exact retryClear _
  have run := Route.block (c := c) path (retryFlagScope e)
  unfold retryOp1 at run
  rw [flag] at run
  by_cases reject : (context (view (bytes a.initial.mem) a.b.connection)).retried = false
  · simp only [decide_eq_true_eq,if_pos reject] at run ⊢
    have target : u.rip + 6 + 249 = a.b.entry + 1441 := by
      rw [pc];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+1441) = true :=
      (e.executable _ (e.geometry.site (d := 1441) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨h.frame.sameMem rfl,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.stage,h.df,h.ambient,h.mem⟩,⟨args.key,args.stored,args.len,args.finish⟩⟩
  · simp only [decide_eq_true_eq,if_neg reject] at run ⊢
    have target : u.rip + 6 = a.b.entry + 1192 := by
      rw [pc];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.frame.sameMem rfl,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.stage,h.df,h.ambient,h.mem⟩,⟨args.key,args.stored,args.len,args.finish⟩⟩

end Quic.TPRead.X86_64
