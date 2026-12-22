import Expected.QuicExpandLabelX86Rights
import Proofs.QuicExpandLabelX86Return

namespace Quic.ExpandLabel.X86_64
open Quic.HkdfExtract
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.ExpandLabel.Registered

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}

open Quic.HeapFree.Registered (Access)

theorem spanAt (valid : ∀ i < n, canonical (atByte a i) = true)
    (fit : a.toNat + n ≤ 2^64) (hi : i+k ≤ n) : Covered a n (atByte a i) k := by
  intro q hq
  rw [plus]
  exact ⟨valid _ (by omega),inside fit (by omega)⟩

theorem fetchOK (e : Entry os base s) (hi : i+k ≤ 530) :
    Covered base 530 (atByte base i) k := spanAt e.codeValid e.codeEnd hi

theorem storeOK (e : Entry os base s) (lo : 856 ≤ i) (hi : i+k ≤ 1432) :
    DataOK s .write (spot s i) k := by
  left
  intro q hq
  unfold spot
  rw [plus]
  refine ⟨e.area.stackValid _ (e.area.stack.absolute (by omega)),?_⟩
  rw [within,e.area.stack.index (by decide),e.area.stack.index (by omega)]
  omega

theorem loadOK (e : Entry os base s) (lo : 856 ≤ i) (hi : i+k ≤ 1440) :
    DataOK s .read (spot s i) k := by
  left
  intro q hq
  unfold spot
  rw [plus]
  refine ⟨e.area.stackValid _ (e.area.stack.absolute (by omega)),?_⟩
  rw [within,e.area.stack.index (by decide),e.area.stack.index (by omega)]
  omega

structure Ranges (s : Cpu) (src dst : Val) (n : Nat) : Prop where
  read : ∀ i < n, DataOK s .read (atByte src i) 1
  write : ∀ i < n, DataOK s .write (atByte dst i) 1

theorem Ranges.label (e : Entry os base s) :
    Ranges s s.regs.rsi (spot s 985) (labelLen s) := by
  have b := e.labels
  constructor
  · exact fun i hi => .inr (.inr (.inl (spanAt e.labelValid e.buffers.label.bound hi)))
  · intro i hi
    rw [plus]
    exact storeOK e (by omega) (by omega)

theorem Ranges.context (e : Entry os base s) :
    Ranges s s.regs.rcx (spot s (986+labelLen s)) (ctxLen s) := by
  have b := e.labels
  have c := e.contexts
  constructor
  · exact fun i hi => .inr (.inr (.inr (spanAt e.contextValid e.buffers.context.bound hi)))
  · intro i hi
    rw [plus]
    exact storeOK e (by omega) (by omega)

theorem Ranges.output (e : Entry os base s) :
    Ranges s (spot s 1296) s.regs.r10 s.regs.r9.toNat := by
  have b : s.regs.r9.toNat ≤ 64 := e.buffers.length
  constructor
  · intro i hi
    rw [plus]
    exact loadOK e (by omega) (by omega)
  · exact fun i hi => .inr (spanAt e.dstValid e.buffers.output.bound hi)

theorem repSafe (e : Entry os base s) {dst : Val} (g : Ranges s src dst n) (pc : i+2 ≤ 530) :
    Safe base s (.body (repLog base src dst i n)) := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    rw [List.mem_range] at hj
    refine ⟨fetchOK e pc,?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact g.read j hj
    · obtain rfl := List.mem_singleton.mp ha
      exact g.write j hj
  · obtain rfl := List.mem_singleton.mp h
    exact ⟨fetchOK e pc,by simp⟩

theorem copySafe (e : Entry os base s) {dst : Val} (g : Ranges s src dst n) :
    Safe base s (.copy (copyLog base s src dst n)) := by
  have code (i n : Nat) (h : i+n ≤ 11) : Covered (copyPC base) 11 (atByte (copyPC base) i) n :=
    spanAt (fun j hj => (e.copySeparate j hj).2) e.copyEnd h
  have first : Covered (copyPC base) 11 (copyPC base) 3 := by
    simpa [atByte] using code 0 3 (by decide)
  have count := loadOK e (i:=1360) (k:=8) (by decide) (by decide)
  have ret := loadOK e (i:=856) (k:=8) (by decide) (by decide)
  intro x hx
  simp only [copyLog,Quic.Copy.X86_64.expectedTrace,List.mem_cons,List.mem_append,
    List.not_mem_nil,or_false,or_assoc] at hx
  rcases hx with rfl | h | rfl | rfl | rfl
  · exact ⟨first,by simpa using count,by simp⟩
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    rw [List.mem_range] at hj
    refine ⟨code 3 2 (by decide),?_,?_⟩
    · simp only [Quic.Copy.X86_64.transfer,Option.mem_some_iff]
      rintro _ rfl
      exact g.read (0+j) (by omega)
    · simp only [Quic.Copy.X86_64.transfer,Option.mem_some_iff]
      rintro _ rfl
      exact g.write (0+j) (by omega)
  · exact ⟨code 3 2 (by decide),by simp,by simp⟩
  · exact ⟨code 5 5 (by decide),by simp,by simp⟩
  · exact ⟨code 10 1 (by decide),by simpa using ret,by simp⟩

end Quic.ExpandLabel.X86_64
