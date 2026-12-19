import Proofs.QuicTPReadX86TokenEdge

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

def copyArgsLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1015,5,[(.write,cell p b 80,8)]⟩,
   ⟨b.entry+1020,4,[]⟩,
   ⟨b.entry+1024,5,[(.write,cell p b 88,8)]⟩,
   ⟨b.entry+1029,5,[]⟩]

theorem copyArgsScope (e : Loaded l a) : Scoped os.profile a.b (copyArgsLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1015)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 80,8))
      (show writes os.profile a.b (cell os.profile a.b 80) 8 from
        .inr (g.frameWord (off := 80) (by cases os <;> decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 1020)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1024)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 88,8))
      (show writes os.profile a.b (cell os.profile a.b 88) 8 from
        .inr (g.frameWord (off := 88) (by cases os <;> decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 1029)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

open Quic.StreamFree.Registered (written wordPreserved)

structure CopyArgs (a : Invocation os) (s : Cpu) (cur last : Address) (wire : Wire) (q : Pending) : Prop where
  mark : MarkedAt a s 1034 cur wire q 2
  dst : s.regs.rdi = tokenBase os.profile a.b
  src : s.regs.rsi = cur
  arg : s.regs.rdx = cell os.profile a.b 80
  count : wordAt (bytes s.mem) (cell os.profile a.b 80) = 16
  out : wordAt (bytes s.mem) (cell os.profile a.b 88) = tokenBase os.profile a.b + 16
  finish : wordAt (bytes s.mem) (cell os.profile a.b 24) = last

theorem spillKept (e : Loaded l a) {i j : Nat} {x : Address} {u : Bytes}
    (store : u = written m (cell os.profile a.b i) x)
    (fit : i+8 ≤ 96) (apart : j+8 ≤ i) :
    wordAt u (cell os.profile a.b j) = wordAt m (cell os.profile a.b j) := by
  have size : 96 ≤ frame os.profile := by cases os <;> decide
  rw [store,wordPreserved _ _ _ _ (by
    rw [e.geometry.cellPos (d := i) (by omega),e.geometry.cellPos (d := j) (by omega)]
    omega)]

theorem copyArgs (e : Loaded l a) (c : Children Cpu)
    (h : MarkedAt a s 1015 cur wire q 2)
    (dst : s.regs.rdi = tokenBase os.profile a.b) (src : s.regs.rsi = cur)
    (num : s.regs.rdx = 16) (finish : wordAt (bytes s.mem) (cell os.profile a.b 24) = last) :
    ∃ t, Route engine os.profile a.b c ((copyArgsLog os.profile a.b).map Observation.step) s t ∧
      CopyArgs a t cur last wire q := by
  have g := e.geometry
  have r0 := tokenMoveStep7 e h.frame h.live h.pc
  let u := tokenMove7 s
  have p1 : u.rip = a.b.entry + 1020 := by
    change s.rip + 5 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have addr : s.regs.rsp+80 = cell os.profile a.b 80 := by rw [h.sp];rfl
  have wr : writes os.profile a.b (cell os.profile a.b 80) 8 :=
    .inr (g.frameWord (by cases os <;> decide) (by decide))
  obtain ⟨f1,store⟩ := store_at e h.frame (t := u) (w := 16) wr (by rw [← addr,← num];rfl)
  obtain ⟨m1,count⟩ := h.mem.spill g (d := 80) (by cases os <;> decide) (by decide)
    (by intro i hi;simp [saved] at hi;omega) store
  have kept := (spillKept e (j := 24) store (by decide) (by decide)).trans finish
  have r1 := tokenMoveStep8 e f1 h.live p1
  let w := tokenMove8 u
  have p2 : w.rip = a.b.entry + 1024 := by
    change u.rip + 4 = _
    rw [p1,BitVec.add_assoc];rfl
  have val : w.regs.rcx = tokenBase os.profile a.b + 16 := by
    change s.regs.rdi + s.regs.rdx = _
    rw [dst,num]
  have f2 : Framed a w := f1.sameMem rfl
  have r2 := tokenMoveStep9 e f2 h.live p2
  let y := tokenMove9 w
  have p3 : y.rip = a.b.entry + 1029 := by
    change w.rip + 5 = _
    rw [p2,BitVec.add_assoc];rfl
  have sp : w.regs.rsp = a.b.fp os.profile := h.sp
  have out : w.regs.rsp+88 = cell os.profile a.b 88 := by rw [sp];rfl
  have wr' : writes os.profile a.b (cell os.profile a.b 88) 8 :=
    .inr (g.frameWord (by cases os <;> decide) (by decide))
  obtain ⟨f3,store'⟩ := store_at e f2 (t := y) (w := tokenBase os.profile a.b + 16)
    wr' (by rw [← out,← val];rfl)
  obtain ⟨m2,stop⟩ := m1.spill g (d := 88) (by cases os <;> decide) (by decide)
    (by intro i hi;simp [saved] at hi;omega) store'
  have count' := (spillKept e (j := 80) store' (by decide) (by decide)).trans count
  have kept' := (spillKept e (j := 24) store' (by decide) (by decide)).trans kept
  have r3 := tokenMoveStep10 e f3 h.live p3
  let t := tokenMove10 y
  have pc : t.rip = a.b.entry + 1034 := by
    change y.rip + 5 = _
    rw [p3,BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (copyArgsLog os.profile a.b) s t := by
    have steps := ((r0.append r1).append r2).append r3
    simpa [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,h.pc,p1,p2,p3,sp,h.sp,cell,copyArgsLog] using steps
  exact ⟨t,.block path (copyArgsScope e),⟨f3.sameMem rfl,h.live,pc,h.sp,h.conn,h.cursor,h.stop,
    h.stage,h.df,h.ambient,m2⟩,dst,src,addr,count',stop,kept'⟩

end Quic.TPRead.X86_64
