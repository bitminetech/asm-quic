import Proofs.QuicTPReadX86CopyFrame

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


def copyEndLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1039,5,[(.read,cell p b 80,8)]⟩,
   ⟨b.entry+1044,5,[(.read,cell p b 88,8)]⟩,
   ⟨b.entry+1049,2,[]⟩]

theorem copyEndScope (e : Loaded l a) : Scoped os.profile a.b (copyEndLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1039)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 80,8))
      (show reads os.profile a.b (cell os.profile a.b 80) 8 from
        .inr (.inr (g.frameRead (d := 80) (by cases os <;> decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 1044)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 88,8))
      (show reads os.profile a.b (cell os.profile a.b 88) 8 from
        .inr (.inr (g.frameRead (d := 88) (by cases os <;> decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 1049)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem copyEnd (e : Loaded l a) (c : Children Cpu)
    (h : LoopAt a s 1039 cur wire q)
    (finish : wordAt (bytes s.mem) (cell os.profile a.b 24) = last) :
    ∃ t, Route engine os.profile a.b c ((copyEndLog os.profile a.b).map Observation.step) s t ∧
      LoopAt a t 1059 cur wire q ∧ wordAt (bytes t.mem) (cell os.profile a.b 24) = last := by
  let u := tokenMove11 s
  let w := tokenMove12 u
  have p1 : u.rip = a.b.entry + 1044 := by
    change s.rip + 5 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have p2 : w.rip = a.b.entry + 1049 := by
    change u.rip + 5 = _
    rw [p1,BitVec.add_assoc];rfl
  have r₁ := tokenMoveStep11 e h.frame h.live h.pc
  have r₂ := tokenMoveStep12 (s := u) e (h.frame.sameMem rfl) h.live p1
  have r₃ := tokenMoveStep13 (s := w) e (h.frame.sameMem rfl) h.live p2
  have su : u.regs.rsp = a.b.fp os.profile := h.sp
  have path : Path engine os.profile a.b (copyEndLog os.profile a.b) s (tokenMove13 w) := by
    simpa [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,copyEndLog,cell,h.pc,h.sp,su,p1,p2] using (r₁.append r₂).append r₃
  have target : w.rip + 2 + 8 = a.b.entry + 1059 := by rw [p2,BitVec.add_assoc,BitVec.add_assoc];rfl
  have canon : canonical (a.b.entry + 1059) = true :=
    (e.executable _ (e.geometry.site (d := 1059) (by rw [size os];decide))).2
  rw [tokenMove13,target,Cpu.setRipChecked,if_pos canon] at path
  exact ⟨_,.block path (copyEndScope e),⟨h.frame.sameMem rfl,h.live,rfl,h.sp,h.conn,h.cursor,
    h.stop,h.stage,h.df,h.ambient,h.mem⟩,finish⟩

end Quic.TPRead.X86_64
