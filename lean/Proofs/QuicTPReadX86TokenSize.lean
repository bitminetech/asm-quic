import Proofs.QuicTPReadX86TokenSites
import Proofs.QuicTPReadToken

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

theorem MarkedAt.tokenError (h : MarkedAt a s 1441 cur wire q 2)
    (fresh : 2 ∉ q.seen) : AtError a s :=
  ⟨cur,wire,tokenState q (tokenValue os.profile a.b (bytes s.mem)),
    h.frame,h.live,h.pc,h.sp,h.conn,h.cursor,h.stop,h.stage,h.df,h.ambient,
    h.mem.tokenSnapshot fresh⟩

def tokenSizeLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+976,6,[(.read,cell p b 16,8)]⟩,
   ⟨b.entry+982,6,[]⟩]

theorem tokenSizeScope (e : Loaded l a) : Scoped os.profile a.b (tokenSizeLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 976)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 16,8))
      (show reads os.profile a.b (cell os.profile a.b 16) 8 from
        .inr (.inr (g.frameRead (d := 16) (by cases os <;> decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 982)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem tokenSizeCheck (e : Loaded l a) (c : Children Cpu)
    (h : MarkedAt a s 976 cur wire q 2) (args : Payload a s cur id n) :
    ∃ t, Route engine os.profile a.b c ((tokenSizeLog os.profile a.b).map Observation.step) s t ∧
      MarkedAt a t (if n.val ≠ 16 then 1441 else 988) cur wire q 2 ∧
      wordAt (bytes t.mem) (cell os.profile a.b 24) = cur + BitVec.ofNat 64 n.val := by
  have p0 := h.pc
  have r0 := tokenOpStep0 e h.frame h.live h.pc
  let u := tokenOp0 s
  have pc : u.rip = a.b.entry + 982 := by
    change s.rip + 6 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := tokenOpStep1 (s := u) e (h.frame.sameMem rfl) h.live pc
  have path : Path engine os.profile a.b (tokenSizeLog os.profile a.b) s (tokenOp1 u) := by
    have steps := r0.append r1
    simpa [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,p0,pc,h.sp,cell,tokenSizeLog] using steps
  have run := Route.block (c := c) path (tokenSizeScope e)
  have flag : Cc.ne.eval u.flags = decide (n.val ≠ 16) := by
    change Cc.ne.eval (Flags.sub .q (s.mem.readSize .q (s.regs.rsp+16)) 16 s.flags) = _
    rw [different,h.sp]
    change decide (s.mem.readSize .q (cell os.profile a.b 16) ≠ 16) = _
    rw [read_word _ _ (e.geometry.frameFit (d := 16) (by cases os <;> decide)),args.len]
    simp only [tokenLength]
  unfold tokenOp1 at run
  rw [flag] at run
  by_cases reject : n.val ≠ 16
  · simp only [decide_eq_true_eq,if_pos reject] at run ⊢
    have target : u.rip + 6 + 453 = a.b.entry + 1441 := by
      rw [pc];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+1441) = true :=
      (e.executable _ (e.geometry.site (d := 1441) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨h.frame.sameMem rfl,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.stage,h.df,h.ambient,h.mem⟩,args.finish⟩
  · simp only [decide_eq_true_eq,if_neg reject] at run ⊢
    have target : u.rip + 6 = a.b.entry + 988 := by
      rw [pc,BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.frame.sameMem rfl,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.stage,h.df,h.ambient,h.mem⟩,args.finish⟩

end Quic.TPRead.X86_64
