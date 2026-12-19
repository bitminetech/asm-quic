import Proofs.QuicTPReadX86ZeroCID
import Proofs.QuicTPReadEraseCID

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

variable {k : Identity}



variable {yes : Bool}

def checkCIDLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1296,6,[(.read,cell p b 80,8)]⟩,
   ⟨b.entry+1302,6,[]⟩]

theorem checkCIDScope (e : Loaded l a) : Scoped os.profile a.b (checkCIDLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1296)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 80,8))
      (show reads os.profile a.b (cell os.profile a.b 80) 8 from
        .inr (.inr (g.frameRead (d := 80) (by cases os <;> decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 1302)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem checkCID (e : Loaded l a) (c : Children Cpu)
    (back : CIDBack a s 1296 cur last wire q yes) :
    ∃ t, Route engine os.profile a.b c ((checkCIDLog os.profile a.b).map Observation.step) s t ∧
      LoopAt a t (if yes then 1308 else 1441) cur wire q ∧
      wordAt (bytes t.mem) (cell os.profile a.b 24) = last := by
  have h := back.loop
  have p0 : s.rip = a.b.entry + 1296 := h.pc
  let u := clearOp6 s
  have pc : u.rip = a.b.entry + 1302 := by
    change s.rip + 6 = _
    rw [p0,BitVec.add_assoc];rfl
  have steps := (clearOpStep6 e h.frame h.live p0).append
    (clearOpStep7 (s := u) e (h.frame.sameMem rfl) h.live pc)
  have path : Path engine os.profile a.b (checkCIDLog os.profile a.b) s (clearOp7 u) := by
    simpa [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,p0,pc,h.sp,cell,checkCIDLog] using steps
  have run := Route.block (c := c) path (checkCIDScope e)
  have flag : Cc.e.eval u.flags = !yes := by
    change Cc.e.eval (Flags.sub .q (s.mem.readSize .q (s.regs.rsp+80)) 0 s.flags) = _
    rw [h.sp]
    change Cc.e.eval (Flags.sub .q (s.mem.readSize .q (cell os.profile a.b 80)) 0 s.flags) = _
    rw [read_word _ _ (e.geometry.frameFit (d := 80) (by cases os <;> decide)),back.result]
    cases yes <;> rfl
  rw [clearOp7,flag] at run
  cases yes
  · have target : u.rip+6+133 = a.b.entry+1441 := by rw [pc];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+1441) = true :=
      (e.executable _ (e.geometry.site (d := 1441) (by rw [size os];decide))).2
    simp only [Bool.not_false,if_true,target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨h.frame.sameMem rfl,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.stage,h.df,h.ambient,h.mem⟩,back.finish⟩
  · have target : u.rip+6 = a.b.entry+1308 := by rw [pc,BitVec.add_assoc];rfl
    simp only [Bool.not_true,Bool.false_eq_true,if_false,target] at run
    exact ⟨_,run,⟨h.frame.sameMem rfl,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.stage,h.df,h.ambient,h.mem⟩,back.finish⟩

end Quic.TPRead.X86_64
