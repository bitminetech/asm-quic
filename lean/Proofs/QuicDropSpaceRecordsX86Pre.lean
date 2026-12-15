import Proofs.QuicDropSpaceRecordsX86Head
import Expected.QuicDropSpaceRecordsX86Baseline
import Proofs.QuicDropSpaceRecordsScan

namespace Quic.DropSpaceRecords.X86_64
open X86
open Quic.Baseline (Region)
open Quic.Put24.Contract (Load Profile)

set_option maxHeartbeats 6500000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

open Registered (Input Buffers Loan Valid Loaded Mirrors Fits view offset conn Public)
open Quic.RecordAt.X86_64 (OS ambient nonvolatile)
open Registered (w wn fits separate position)
variable {os : OS} {c : Call os} {s t : Cpu} {m : Mem} {d : Bytes} {k : Public} {i : Nat}

open Quic.TPInt.X86_64 (read_write_word)

theorem linkSlot (c : Call os) : Fits (stack c.a.b) (link c.key) 8 := by
  simpa [addr,link] using c.slot (i := 0) (by decide)

theorem argSlot (c : Call os) : Fits (stack c.a.b) (arg c.key) 8 := c.slot (i := 40) (by decide)

theorem outSlot (c : Call os) : Fits (stack c.a.b) (out c.key) 8 := c.slot (i := 48) (by decide)

theorem outWritable (c : Call os) : ∀ i < 8, c.loan.exclusive (addr (out c.key) i) := by
  intro j hj
  apply c.valid.writes (c.a.b.frame os.profile) (by simp)
  rw [c.frameEq]
  have room : (scratch c.a.b).Valid := by
    have fs := c.fs
    simp only [Region.Valid,scratch,stack] at *
    omega
  exact (fits room (i := 48) (n := 8) (by simp [scratch]) (by decide)).atByte room _ hj

theorem frameSeparate (k : Public) : Apart (link k) 8 (out k) 8 ∧ Apart (arg k) 8 (out k) 8 := by
  constructor
  · simpa [link,addr,out] using disjoint (fp k) 0 48 8 8 (by decide) (by decide) (by omega)
  · exact disjoint (fp k) 40 48 8 8 (by decide) (by decide) (by omega)

theorem slotAlign (c : Call os) : (arg c.key).toNat % 8 = 0 ∧ (out c.key).toNat % 8 = 0 := by
  have := c.fpAlign
  simp only [arg,out,BitVec.toNat_add]
  change ((fp c.key).toNat+40)%2^64%8 = 0 ∧ ((fp c.key).toNat+48)%2^64%8 = 0
  omega

theorem protectedOut (c : Call os) (r : Region)
    (hr : r ∈ [caller c.a.b,recordCode c.a.b,spaceCode c.a.b,tidyCode c.a.b]) :
    ∀ i j, i < r.size → j < 8 → addr r.base i ≠ addr (out c.key) j := by
  obtain ⟨v,_,sep,_⟩ := c.protectedText r hr
  have full : Fits r r.base r.size := ⟨Nat.le_refl _,Nat.le_refl _⟩
  exact fun i j hi hj => separate v c.fs sep full (outSlot c) i hi j hj

structure Nested (c : Call os) (d : Bytes) (s : Cpu) : Prop where
  mem : Context c d 6 s.mem
  live : s.ms = none
  fixed : ambient s = ambient c.s
  sp : s.regs.rsp = link c.key
  rbx : s.regs.rbx = connection c.key
  rbp : s.regs.rbp = w c.a.q.space
  r15 : s.regs.r15 = c.a.b.state

theorem Nested.direction (h : Nested c d s) : s.flags.df = false :=
  (congrArg (fun p => p.2.2.2.2.2) h.fixed).trans c.direction

theorem Nested.restore (h : Nested c d s) (mem : Context c d 6 t.mem)
    (live : t.ms = none) (fixed : ambient t = ambient s)
    (sp : t.regs.rsp = s.regs.rsp+8) (same : nonvolatile t = nonvolatile s) : Config c d t :=
  ⟨⟨mem,live,fixed.trans h.fixed,by rw [sp,h.sp];rfl⟩,
   (congrArg Prod.fst same).trans h.rbx,(congrArg (·.2.1) same).trans h.rbp,
   (congrArg (·.2.2.2.2.2) same).trans h.r15⟩

theorem Context.putOut (h : Context c d 6 m) (v : Val) :
    Context c d 6 (m.writeSize .q (out c.key) v) := h.push (by decide) 48 (by decide) v

theorem Context.putLink (h : Context c d 6 m) (v : Val) :
    Context c d 6 (m.writeSize .q (X86_64.link c.key) v) := by
  simpa [X86_64.link,addr] using h.push (by decide) 0 (by decide) v

def prepare (k : Public) (m : Mem) (x ip : Val) :=
  (m.writeSize .q (arg k) x).writeSize .q (link k) ip

theorem Context.startCall (h : Context c d 6 m) (x ip : Val) :
    Context c d 6 (prepare c.key m x ip) :=
  (h.push (by decide) 40 (by decide) x).putLink ip

theorem prepared (k : Public) (m : Mem) (x ip : Val) :
    (prepare k m x ip).readSize .q (arg k) = x ∧
    (prepare k m x ip).readSize .q (link k) = ip := by
  refine ⟨?_,read_write_word _ _ _⟩
  have other := readOther (m.writeSize .q (arg k) x) (fp k) 40 0 ip (by decide) (by omega)
  have input := read_write_word m (arg k) x
  simpa [prepare,link,addr,arg] using other.trans input

end Quic.DropSpaceRecords.X86_64
