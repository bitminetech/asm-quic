import Proofs.QuicCvPutX86_64Loop
import Proofs.QuicCvPutCopy

namespace Quic.CvPut.X86_64
open X86 Quic.Baseline
open Quic.Put24.Contract (Profile Load)
set_option maxRecDepth 12000
set_option maxHeartbeats 3200000

structure Copying (k : Public) (initial : Mem) (s : State) (i : Nat) : Prop where
  pc : s.cpu.rip = atOffset k.entry (if i = 32 then 169 else 153)
  live : s.cpu.ms = none
  img : Image k.entry s
  src : s.cpu.regs.rsi = k.hash
  dst : s.cpu.regs.rdx = k.output
  index : s.cpu.regs.rcx = BitVec.ofNat 64 i
  data : Writes (atOffset k.output 8) (part k initial.read i) initial.read s.cpu.mem.read

theorem copyRun {p : Profile} {k : Public} {initial : Mem} {s : State}
    (g : Geometry p 178 k) (ok : requiredSize ≤ k.capacity)
    (canon : CanonicalCode k.entry)
    (i n : Nat) (len : i+n = 32) (h : Copying k initial s i) :
    ∃ t : Cpu, Segment k.entry k.resume s (events k (loop i n)) {s with cpu := t} ∧
      CoreFrame s.cpu t ∧ t.regs.rsp = s.cpu.regs.rsp ∧ Copying k initial {s with cpu := t} 32 := by
  induction n generalizing i s with
  | zero =>
    have : i = 32 := len
    subst i
    exact ⟨s.cpu,.atEnd _,.refl _,rfl,h⟩
  | succ n ih =>
    have hi : i < 32 := by omega
    have pc := h.pc
    rw [if_neg (by omega : i ≠ 32)] at pc
    obtain ⟨path,img,frame,write⟩ := oneTurn k s i hi pc h.live h.img
      (fun j hj => g.away hj) (canon 153 (by decide)) h.dst h.src h.index
      (fun j hj => g.noOverlap ok (r := codeRegion 178 k) (by simp [readLoans]) (by omega) hj)
    let u := {s with cpu := nextByte k s.cpu i}
    have more : Copying k initial u (i+1) :=
      ⟨rfl,h.live,img,h.src,h.dst,rfl,extendPart g ok i hi h.data write⟩
    obtain ⟨t,tail,kept,sp,result⟩ := ih _ (by omega) more
    refine ⟨t,?_,frame.trans kept,sp,result⟩
    rw [loop,events,List.map_append]
    exact path.join tail

theorem preservedStack {os : OS} {l : Load os.profile} {s : State} (e : Loaded os l s)
    (ok : requiredSize ≤ (key l s).capacity)
    {m : Mem} (w : Writes (atOffset (key l s).output 8) (contentBytes (key l s) s.cpu.mem.read)
      s.cpu.mem.read m.read) :
    m.readSize .q s.cpu.regs.rsp = continuation l := by
  rw [← e.link]
  have same (i : Nat) (hi : i < 8) :
      m.read (atOffset s.cpu.regs.rsp i) = s.cpu.mem.read (atOffset s.cpu.regs.rsp i) :=
    w.stable e.geometry ok (r := stackRegion os.profile (key l s)) (by simp [readLoans])
      (by cases os <;> exact hi)
  have aux (i n : Nat) (fit : i+n ≤ 8) :
      m.readN (atOffset s.cpu.regs.rsp i) n = s.cpu.mem.readN (atOffset s.cpu.regs.rsp i) n := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih =>
      simp only [Mem.readN,same i (by omega)]
      rw [show atOffset s.cpu.regs.rsp i + 1 = atOffset s.cpu.regs.rsp (i+1) by
        simp [atOffset,BitVec.ofNat_add,BitVec.add_assoc]]
      rw [ih _ (by omega)]
  simpa [atOffset] using aux 0 8 (by decide)

end Quic.CvPut.X86_64
