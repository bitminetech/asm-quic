import Proofs.QuicTPReadX86IntegerCheckSites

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

def exactLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+624,5,[(.read,cell p b 24,8)]⟩,
   ⟨b.entry+629,6,[]⟩]

theorem exactScope (e : Loaded l a) : Scoped os.profile a.b (exactLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 624)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 24,8))
      (show reads os.profile a.b (cell os.profile a.b 24) 8 from
        .inr (.inr (g.frameRead (d := 24) (by cases os <;> decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 629)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem checkEnd {ptr value : Address} (e : Loaded l a) (c : Children Cpu)
    (h : LoopAt a s 624 cur wire q) (args : IntegerArgs a s key last)
    (pos : s.regs.rax = ptr) (val : s.regs.rdx = value) :
    ∃ t, Route engine os.profile a.b c ((exactLog os.profile a.b).map Observation.step) s t ∧
      LoopAt a t (if ptr ≠ last then 1441 else 635) cur wire q ∧
      IntegerArgs a t key last ∧ t.regs.rdx = value := by
  let u := exactOp0 s
  have pc : u.rip = a.b.entry + 629 := by
    change s.rip + 5 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have steps := (exactOpStep0 e h.frame h.live h.pc).append
    (exactOpStep1 (s := u) e (h.frame.sameMem rfl) h.live pc)
  have path : Path engine os.profile a.b (exactLog os.profile a.b) s (exactOp1 u) := by
    simpa [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,h.pc,pc,h.sp,cell,exactLog] using steps
  have run := Route.block (c := c) path (exactScope e)
  have cond : Cc.ne.eval u.flags = decide (ptr ≠ last) := by
    change Cc.ne.eval (Flags.sub .q s.regs.rax (s.mem.readSize .q (s.regs.rsp+24)) s.flags) = _
    rw [different,pos,h.sp]
    change decide (ptr ≠ s.mem.readSize .q (cell os.profile a.b 24)) = _
    rw [read_word _ _ (e.geometry.frameFit (d := 24) (by cases os <;> decide)),args.finish]
  unfold exactOp1 at run
  rw [cond] at run
  by_cases bad : ptr ≠ last
  · simp only [decide_eq_true_eq,if_pos bad] at run ⊢
    have target : u.rip + 6 + 806 = a.b.entry + 1441 := by
      rw [pc];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+1441) = true :=
      (e.executable _ (e.geometry.site (d := 1441) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨h.frame.sameMem rfl,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.stage,h.df,h.ambient,h.mem⟩,⟨args.tag,args.finish⟩,val⟩
  · simp only [decide_eq_true_eq,if_neg bad] at run ⊢
    have target : u.rip + 6 = a.b.entry + 635 := by
      rw [pc];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.frame.sameMem rfl,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.stage,h.df,h.ambient,h.mem⟩,⟨args.tag,args.finish⟩,val⟩

end Quic.TPRead.X86_64
