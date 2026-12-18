import GordonRemote16NPart07

namespace GordonRemote

theorem r16N_195 : Checked 16 false 9 4 32849 49280 false :=
  check_sound 16 9 false false 4 32849 49280 0x45308a42058b5b0c92986b619440aca24956231463184c5508a9184ca510cc2906b5946d594ad30c8c6b06d6884a188a918da40ad2c4a4c1184824b0411106b2314620ccd611ac484cb30ca31316c10d4d60d4c194c8 0 (by decide +kernel)

theorem r16N_184 : Checked 16 true 10 6 32833 32896 false :=
  and_step 16 9 6 32833 32896 false [1, 2, 3, 4, 5, 6, 8, 11, 12, 13, 14] (by decide)
    ⟨r16N_185, r16N_186, r16N_187, r16N_188, r16N_189, r16N_190, r16N_191, r16N_192, r16N_193, r16N_194, r16N_195, trivial⟩

theorem r16N_183 : Checked 16 false 11 15 32769 32768 false :=
  or_step 16 10 15 32769 32768 7 false (by decide) r16N_184

theorem r16N_0 : Checked 16 true 12 0 1 0 false :=
  and_step 16 11 0 1 0 false [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (by decide)
    ⟨r16N_1, r16N_14, r16N_27, r16N_40, r16N_53, r16N_66, r16N_79, r16N_92, r16N_105, r16N_118, r16N_131, r16N_144, r16N_157, r16N_170, r16N_183, trivial⟩

end GordonRemote
