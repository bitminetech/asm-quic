import Expected.QuicHkdfExtractX86Rights
import Proofs.QuicHkdfExtractX86Start

namespace Quic.HkdfExtract.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.HkdfExtract.Registered

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}

open Quic.HeapFree.Registered (Access)

theorem spanAt (valid : ∀ i < n, canonical (atByte a i) = true)
    (fit : a.toNat + n ≤ 2^64) (hi : i+k ≤ n) : Span a n (atByte a i) k := by
  intro q hq
  rw [plus]
  exact ⟨valid _ (by omega),inside fit (by omega)⟩

theorem fetchOK (e : Entry os base s) (hi : i+k ≤ 371) :
    Span base 371 (atByte base i) k := spanAt e.codeValid e.codeEnd hi

theorem storeOK (e : Entry os base s) (lo : 840 ≤ i) (hi : i+k ≤ 1224) :
    DataOK s .write (spot s i) k := by
  intro q hq
  unfold spot
  rw [plus]
  refine ⟨e.area.stackValid _ (e.area.stack.absolute (by omega)),?_⟩
  rw [within,e.area.stack.index (by decide),e.area.stack.index (by omega)]
  omega

theorem loadOK (e : Entry os base s) (lo : 840 ≤ i) (hi : i+k ≤ 1232) :
    DataOK s .read (spot s i) k := by
  left
  intro q hq
  unfold spot
  rw [plus]
  refine ⟨e.area.stackValid _ (e.area.stack.absolute (by omega)),?_⟩
  rw [within,e.area.stack.index (by decide),e.area.stack.index (by omega)]
  omega

theorem sourceOK (e : Entry os base s) (arg : src = s.regs.rdi ∨ src = s.regs.rsi)
    (ne : src ≠ 0) (hi : i < 32) : DataOK s .read (atByte src i) 1 := by
  have valid := e.sourceValid src arg ne
  right
  rcases arg with rfl | rfl
  · exact .inl ⟨ne,spanAt valid (e.buffers.salt ne).1 hi⟩
  · exact .inr ⟨ne,spanAt valid (e.buffers.ikm ne).1 hi⟩

theorem repSafe (e : Entry os base s) (arg : src = s.regs.rdi ∨ src = s.regs.rsi)
    (ne : src ≠ 0) (lo : 840 ≤ k) (hi : k+32 ≤ 1224) (pc : i+2 ≤ 371) :
    Safe base s (.body (repLog base src (spot s k) i)) := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    rw [List.mem_range] at hj
    refine ⟨fetchOK e pc,?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact sourceOK e arg ne hj
    · obtain rfl := List.mem_singleton.mp ha
      change DataOK s .write (atByte (atByte (bottom s) k) j) 1
      rw [plus]
      exact storeOK e (by omega) (by omega)
  · obtain rfl := List.mem_singleton.mp h
    exact ⟨fetchOK e pc,by simp⟩

theorem zeroSafe (e : Entry os base s) (lo : 840 ≤ k) (hi : k+32 ≤ 1224) :
    Safe base s (.zero (zeroLog base s k)) := by
  have code (i n : Nat) (h : i+n ≤ 11) : Span (zeroPC base) 11 (atByte (zeroPC base) i) n :=
    spanAt (fun j hj => (e.zeroSeparate j hj).2) e.zeroEnd h
  have first : Span (zeroPC base) 11 (zeroPC base) 3 := by
    simpa [atByte] using code 0 3 (by decide)
  have count := loadOK e (i:=1152) (k:=8) (by decide) (by decide)
  have ret := loadOK e (i:=840) (k:=8) (by decide) (by decide)
  intro x hx
  simp only [zeroLog,Quic.Zero.X86_64.expectedTrace,List.mem_cons,List.mem_append,
    List.not_mem_nil,or_false,or_assoc] at hx
  rcases hx with rfl | rfl | h | rfl | rfl
  · exact ⟨first,by simpa using count,by simp⟩
  · exact ⟨code 3 5 (by decide),by simp,by simp⟩
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    rw [List.mem_range] at hj
    refine ⟨code 8 2 (by decide),?_,?_⟩
    · simp [Quic.Zero.X86_64.transfer]
    · simp only [Quic.Zero.X86_64.transfer,Option.mem_some_iff]
      rintro _ rfl
      change DataOK s .write (atByte (atByte (bottom s) k) (0+j)) 1
      rw [plus]
      exact storeOK e (by omega) (by omega)
  · exact ⟨code 8 2 (by decide),by simp,by simp⟩
  · exact ⟨code 10 1 (by decide),by simpa using ret,by simp⟩

theorem copySafe (e : Entry os base s) (arg : src = s.regs.rdi ∨ src = s.regs.rsi)
    (ne : src ≠ 0) (lo : 840 ≤ k) (hi : k+32 ≤ 1224) :
    Safe base s (.copy (copyLog base s src k)) := by
  have code (i n : Nat) (h : i+n ≤ 11) : Span (copyPC base) 11 (atByte (copyPC base) i) n :=
    spanAt (fun j hj => (e.copySeparate j hj).2) e.copyEnd h
  have first : Span (copyPC base) 11 (copyPC base) 3 := by
    simpa [atByte] using code 0 3 (by decide)
  have count := loadOK e (i:=1152) (k:=8) (by decide) (by decide)
  have ret := loadOK e (i:=840) (k:=8) (by decide) (by decide)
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
      exact sourceOK e arg ne (by omega : 0+j < 32)
    · simp only [Quic.Copy.X86_64.transfer,Option.mem_some_iff]
      rintro _ rfl
      change DataOK s .write (atByte (atByte (bottom s) k) (0+j)) 1
      rw [plus]
      exact storeOK e (by omega) (by omega)
  · exact ⟨code 3 2 (by decide),by simp,by simp⟩
  · exact ⟨code 5 5 (by decide),by simp,by simp⟩
  · exact ⟨code 10 1 (by decide),by simpa using ret,by simp⟩

end Quic.HkdfExtract.X86_64
