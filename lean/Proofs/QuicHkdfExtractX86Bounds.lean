import Proofs.QuicHkdfExtractX86Access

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

theorem quietOK {w : Nat} (h : Span base 371 a w) : BodyOK base s ⟨a,w,[]⟩ :=
  ⟨h,by simp⟩

theorem oneOK {w : Nat} {mode : Access} (h : Span base 371 a w) (d : DataOK s mode v n) :
    BodyOK base s ⟨a,w,[(mode,v,n)]⟩ := ⟨h,by simpa using d⟩

theorem initLog_safe (e : Entry os base s) :
    Safe base s (.body (initLog base s)) := by
  simp only [Safe,List.forall_mem_cons,initLog,saveLog,List.cons_append,List.nil_append]
  exact ⟨oneOK (fetchOK e (i:=0) (k:=1) (by decide))
      (show DataOK s .write (s.regs.rsp - BitVec.ofNat 64 0 - 8) 8 from by
        rw [show s.regs.rsp - BitVec.ofNat 64 0 - 8 = spot s 1216 by unfold spot atByte bottom;bv_omega]
        exact storeOK e (by decide) (by decide)),
    oneOK (fetchOK e (i:=1) (k:=1) (by decide))
      (show DataOK s .write (s.regs.rsp - BitVec.ofNat 64 8 - 8) 8 from by
        rw [show s.regs.rsp - BitVec.ofNat 64 8 - 8 = spot s 1208 by unfold spot atByte bottom;bv_omega]
        exact storeOK e (by decide) (by decide)),
    oneOK (fetchOK e (i:=2) (k:=2) (by decide))
      (show DataOK s .write (s.regs.rsp - BitVec.ofNat 64 16 - 8) 8 from by
        rw [show s.regs.rsp - BitVec.ofNat 64 16 - 8 = spot s 1200 by unfold spot atByte bottom;bv_omega]
        exact storeOK e (by decide) (by decide)),
    oneOK (fetchOK e (i:=4) (k:=2) (by decide))
      (show DataOK s .write (s.regs.rsp - BitVec.ofNat 64 24 - 8) 8 from by
        rw [show s.regs.rsp - BitVec.ofNat 64 24 - 8 = spot s 1192 by unfold spot atByte bottom;bv_omega]
        exact storeOK e (by decide) (by decide)),
    oneOK (fetchOK e (i:=6) (k:=2) (by decide))
      (show DataOK s .write (s.regs.rsp - BitVec.ofNat 64 32 - 8) 8 from by
        rw [show s.regs.rsp - BitVec.ofNat 64 32 - 8 = spot s 1184 by unfold spot atByte bottom;bv_omega]
        exact storeOK e (by decide) (by decide)),
    oneOK (fetchOK e (i:=8) (k:=2) (by decide))
      (show DataOK s .write (s.regs.rsp - BitVec.ofNat 64 40 - 8) 8 from by
        rw [show s.regs.rsp - BitVec.ofNat 64 40 - 8 = spot s 1176 by unfold spot atByte bottom;bv_omega]
        exact storeOK e (by decide) (by decide)),
    quietOK (fetchOK e (i:=10) (k:=7) (by decide)),
    quietOK (fetchOK e (i:=17) (k:=3) (by decide)),
    quietOK (fetchOK e (i:=20) (k:=3) (by decide)),
    quietOK (fetchOK e (i:=23) (k:=3) (by decide)),
    quietOK (fetchOK e (i:=26) (k:=5) (by decide)),
    oneOK (fetchOK e (i:=31) (k:=5) (by decide))
      (show DataOK s .write (spot s 848+48) 8 from by
        rw [show spot s 848+48 = spot s 896 by unfold spot atByte bottom;bv_omega]
        exact storeOK e (by decide) (by decide)),
    oneOK (fetchOK e (i:=36) (k:=9) (by decide))
      (show DataOK s .write (spot s 848+32) 8 from by
        rw [show spot s 848+32 = spot s 880 by unfold spot atByte bottom;bv_omega]
        exact storeOK e (by decide) (by decide)),
    oneOK (fetchOK e (i:=45) (k:=9) (by decide))
      (show DataOK s .write (spot s 848+40) 8 from by
        rw [show spot s 848+40 = spot s 888 by unfold spot atByte bottom;bv_omega]
        exact storeOK e (by decide) (by decide)),
    oneOK (fetchOK e (i:=54) (k:=5) (by decide))
      (show DataOK s .write (spot s 848+104) 8 from by
        rw [show spot s 848+104 = spot s 952 by unfold spot atByte bottom;bv_omega]
        exact storeOK e (by decide) (by decide)),
    oneOK (fetchOK e (i:=59) (k:=9) (by decide))
      (show DataOK s .write (spot s 848+88) 8 from by
        rw [show spot s 848+88 = spot s 936 by unfold spot atByte bottom;bv_omega]
        exact storeOK e (by decide) (by decide)),
    oneOK (fetchOK e (i:=68) (k:=9) (by decide))
      (show DataOK s .write (spot s 848+96) 8 from by
        rw [show spot s 848+96 = spot s 944 by unfold spot atByte bottom;bv_omega]
        exact storeOK e (by decide) (by decide)),by simp⟩

theorem clearLog77_safe (e : Entry os base s) :
    Safe base s (.body (clearLog77 base s)) := by
  simp only [Safe,List.forall_mem_cons,clearLog77]
  exact ⟨quietOK (fetchOK e (i:=77) (k:=5) (by decide)),
    quietOK (fetchOK e (i:=82) (k:=5) (by decide)),
    oneOK (fetchOK e (i:=87) (k:=8) (by decide))
      (show DataOK s .write (spot s 848+304) 8 from by
        rw [show spot s 848+304 = spot s 1152 by unfold spot atByte bottom;bv_omega]
        exact storeOK e (by decide) (by decide)),
    quietOK (fetchOK e (i:=95) (k:=8) (by decide)),
    oneOK (fetchOK e (i:=103) (k:=5) (by decide))
      (show DataOK s .write (spot s 848-8) 8 from by
        rw [show spot s 848-8 = spot s 840 by unfold spot atByte bottom;bv_omega]
        exact storeOK e (by decide) (by decide)),by simp⟩

theorem clearLog108_safe (e : Entry os base s) :
    Safe base s (.body (clearLog108 base s)) := by
  simp only [Safe,List.forall_mem_cons,clearLog108]
  exact ⟨quietOK (fetchOK e (i:=108) (k:=5) (by decide)),
    quietOK (fetchOK e (i:=113) (k:=5) (by decide)),
    oneOK (fetchOK e (i:=118) (k:=8) (by decide))
      (show DataOK s .write (spot s 848+304) 8 from by
        rw [show spot s 848+304 = spot s 1152 by unfold spot atByte bottom;bv_omega]
        exact storeOK e (by decide) (by decide)),
    quietOK (fetchOK e (i:=126) (k:=8) (by decide)),
    oneOK (fetchOK e (i:=134) (k:=5) (by decide))
      (show DataOK s .write (spot s 848-8) 8 from by
        rw [show spot s 848-8 = spot s 840 by unfold spot atByte bottom;bv_omega]
        exact storeOK e (by decide) (by decide)),by simp⟩

theorem testLog139_safe (e : Entry os base s) :
    Safe base s (.body (testLog139 base)) := by
  simp only [Safe,List.forall_mem_cons,testLog139]
  exact ⟨quietOK (fetchOK e (i:=139) (k:=3) (by decide)),
    quietOK (fetchOK e (i:=142) (k:=2) (by decide)),by simp⟩

theorem checkLog144_safe (e : Entry os base s) :
    Safe base s (.body (checkLog144 base)) := by
  simp only [Safe,List.forall_mem_cons,checkLog144]
  exact ⟨quietOK (fetchOK e (i:=144) (k:=5) (by decide)),
    quietOK (fetchOK e (i:=149) (k:=3) (by decide)),
    quietOK (fetchOK e (i:=152) (k:=5) (by decide)),
    quietOK (fetchOK e (i:=157) (k:=3) (by decide)),
    quietOK (fetchOK e (i:=160) (k:=3) (by decide)),
    quietOK (fetchOK e (i:=163) (k:=3) (by decide)),
    quietOK (fetchOK e (i:=166) (k:=2) (by decide)),by simp⟩

theorem testLog227_safe (e : Entry os base s) :
    Safe base s (.body (testLog227 base)) := by
  simp only [Safe,List.forall_mem_cons,testLog227]
  exact ⟨quietOK (fetchOK e (i:=227) (k:=3) (by decide)),
    quietOK (fetchOK e (i:=230) (k:=2) (by decide)),by simp⟩

theorem checkLog232_safe (e : Entry os base s) :
    Safe base s (.body (checkLog232 base)) := by
  simp only [Safe,List.forall_mem_cons,checkLog232]
  exact ⟨quietOK (fetchOK e (i:=232) (k:=5) (by decide)),
    quietOK (fetchOK e (i:=237) (k:=3) (by decide)),
    quietOK (fetchOK e (i:=240) (k:=5) (by decide)),
    quietOK (fetchOK e (i:=245) (k:=3) (by decide)),
    quietOK (fetchOK e (i:=248) (k:=3) (by decide)),
    quietOK (fetchOK e (i:=251) (k:=3) (by decide)),
    quietOK (fetchOK e (i:=254) (k:=2) (by decide)),by simp⟩

theorem launchLog_safe (e : Entry os base s) :
    Safe base s (.body (launchLog base s)) := by
  simp only [Safe,List.forall_mem_cons,launchLog]
  exact ⟨oneOK (fetchOK e (i:=315) (k:=12) (by decide))
      (show DataOK s .write (spot s 848+144) 8 from by
        rw [show spot s 848+144 = spot s 992 by unfold spot atByte bottom;bv_omega]
        exact storeOK e (by decide) (by decide)),
    quietOK (fetchOK e (i:=327) (k:=5) (by decide)),
    quietOK (fetchOK e (i:=332) (k:=5) (by decide)),
    quietOK (fetchOK e (i:=337) (k:=8) (by decide)),
    quietOK (fetchOK e (i:=345) (k:=3) (by decide)),
    oneOK (fetchOK e (i:=348) (k:=5) (by decide))
      (show DataOK s .write (spot s 848-8) 8 from by
        rw [show spot s 848-8 = spot s 840 by unfold spot atByte bottom;bv_omega]
        exact storeOK e (by decide) (by decide)),by simp⟩

theorem popLog_safe (e : Entry os base s) :
    Safe base s (.body (popLog base s.regs.rsp)) := by
  simp only [Safe,List.forall_mem_cons,popLog]
  exact ⟨quietOK (fetchOK e (i:=353) (k:=7) (by decide)),
    oneOK (fetchOK e (i:=360) (k:=2) (by decide))
      (show DataOK s .read (s.regs.rsp-48) 8 from by
        rw [show s.regs.rsp-48 = spot s 1176 by unfold spot atByte bottom;bv_omega]
        exact loadOK e (by decide) (by decide)),
    oneOK (fetchOK e (i:=362) (k:=2) (by decide))
      (show DataOK s .read (s.regs.rsp-40) 8 from by
        rw [show s.regs.rsp-40 = spot s 1184 by unfold spot atByte bottom;bv_omega]
        exact loadOK e (by decide) (by decide)),
    oneOK (fetchOK e (i:=364) (k:=2) (by decide))
      (show DataOK s .read (s.regs.rsp-32) 8 from by
        rw [show s.regs.rsp-32 = spot s 1192 by unfold spot atByte bottom;bv_omega]
        exact loadOK e (by decide) (by decide)),
    oneOK (fetchOK e (i:=366) (k:=2) (by decide))
      (show DataOK s .read (s.regs.rsp-24) 8 from by
        rw [show s.regs.rsp-24 = spot s 1200 by unfold spot atByte bottom;bv_omega]
        exact loadOK e (by decide) (by decide)),
    oneOK (fetchOK e (i:=368) (k:=1) (by decide))
      (show DataOK s .read (s.regs.rsp-16) 8 from by
        rw [show s.regs.rsp-16 = spot s 1208 by unfold spot atByte bottom;bv_omega]
        exact loadOK e (by decide) (by decide)),
    oneOK (fetchOK e (i:=369) (k:=1) (by decide))
      (show DataOK s .read (s.regs.rsp-8) 8 from by
        rw [show s.regs.rsp-8 = spot s 1216 by unfold spot atByte bottom;bv_omega]
        exact loadOK e (by decide) (by decide)),
    oneOK (fetchOK e (i:=370) (k:=1) (by decide))
      (show DataOK s .read (s.regs.rsp) 8 from by
        rw [show s.regs.rsp = spot s 1224 by unfold spot atByte bottom;bv_omega]
        exact loadOK e (by decide) (by decide)),by simp⟩

end Quic.HkdfExtract.X86_64
